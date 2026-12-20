//! A retry spans several driver, guard and kernel processes. Enforce one
//! absolute deadline across pipe I/O, process exit and final tool revalidation.
use crate::certified_strict::{Failure, fail};
use spock_report::evidence::EvidenceError;
use std::process::{Command, Output};
use std::time::{Duration, Instant};

pub(super) const WINDOW: Duration = Duration::from_secs(120);
pub(super) const RESERVE: Duration = Duration::from_secs(60);

pub(super) fn proposal_deadline(start: Instant, now: Instant) -> Option<Instant> {
    let end = start + WINDOW - RESERVE;
    (now < end).then_some(end)
}

pub(super) fn check(end: Instant) -> Result<(), Failure> {
    if Instant::now() >= end {
        return fail(EvidenceError::TimedOut, "automatic induction deadline");
    }
    Ok(())
}

/// Metadata checks alone cannot bound a read: a previously regular path
/// can be replaced between stat and open. Only run read-only Rust work
/// here, never subprocesses. On timeout this one-shot CLI returns 150
/// without joining a blocked reader. Process exit releases its resources.
pub(super) fn read<T: Send + 'static>(
    end: Option<Instant>,
    job: impl FnOnce() -> Result<T, Failure> + Send + 'static,
) -> Result<T, Failure> {
    use crate::certified_strict::proof::bundle::io_error;
    use std::sync::mpsc::{RecvTimeoutError, sync_channel};

    let Some(end) = end else { return job() };
    check(end)?;
    let (tx, rx) = sync_channel(1);
    std::thread::Builder::new()
        .stack_size(8 * 1024 * 1024)
        .spawn(move || {
            let _ = tx.send(job());
        })
        .map_err(io_error)?;
    let result = rx.recv_timeout(end.saturating_duration_since(Instant::now()));
    check(end)?;
    match result {
        Ok(answer) => answer,
        Err(RecvTimeoutError::Timeout) => {
            fail(EvidenceError::TimedOut, "automatic induction deadline")
        }
        Err(RecvTimeoutError::Disconnected) => {
            fail(EvidenceError::ToolFailure { exit: None }, "recheck reader stopped")
        }
    }
}

#[cfg(unix)]
pub(in crate::certified_strict) fn output(
    cmd: &mut Command,
    input: &[u8],
    end: Instant,
) -> Result<Output, Failure> {
    use crate::certified_strict::malformed;
    use crate::certified_strict::proof::bundle::io_error;
    use std::io::{Read, Write};
    use std::os::unix::process::CommandExt;
    use std::process::Stdio;
    use std::thread;

    fn read(mut pipe: impl Read) -> std::io::Result<Vec<u8>> {
        let mut buf = Vec::new();
        pipe.read_to_end(&mut buf)?;
        Ok(buf)
    }

    check(end)?;
    let mut child = cmd
        .process_group(0)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(io_error)?;
    thread::scope(|scope| {
        // Do not reap the leader while a descendant might still hold a pipe.
        // Until then the OS cannot reuse its PID for an unrelated group.
        let mut collect = || {
            let (Some(mut tx), Some(out), Some(err)) =
                (child.stdin.take(), child.stdout.take(), child.stderr.take())
            else {
                return malformed("missing proof process pipes");
            };
            let writer = thread::Builder::new()
                .spawn_scoped(scope, move || tx.write_all(input))
                .map_err(io_error)?;
            let stdout =
                thread::Builder::new().spawn_scoped(scope, move || read(out)).map_err(io_error)?;
            let stderr =
                thread::Builder::new().spawn_scoped(scope, move || read(err)).map_err(io_error)?;
            loop {
                check(end)?;
                if writer.is_finished() && stdout.is_finished() && stderr.is_finished() {
                    break;
                }
                thread::sleep(Duration::from_millis(5));
            }
            let join_error = |_| std::io::Error::other("proof pipe thread failed");
            writer.join().map_err(join_error).and_then(|r| r).map_err(io_error)?;
            let stdout = stdout.join().map_err(join_error).and_then(|r| r).map_err(io_error)?;
            let stderr = stderr.join().map_err(join_error).and_then(|r| r).map_err(io_error)?;
            loop {
                check(end)?;
                if let Some(status) = child.try_wait().map_err(io_error)? {
                    return Ok(Output { status, stdout, stderr });
                }
                thread::sleep(Duration::from_millis(5));
            }
        };
        let result = collect();
        if result.is_err() {
            // SAFETY: process_group(0) created a private group headed by
            // this still-unreaped child. Only its group receives the signal.
            if let Ok(pid) = i32::try_from(child.id())
                && pid > 1
            {
                unsafe {
                    libc::killpg(pid, libc::SIGKILL);
                }
            }
            let _ = child.kill();
            let _ = child.wait();
        }
        result
    })
}

#[cfg(not(unix))]
pub(in crate::certified_strict) fn output(
    _: &mut Command,
    _: &[u8],
    _: Instant,
) -> Result<Output, Failure> {
    fail(EvidenceError::TimedOut, "automatic induction requires process groups")
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    #[test]
    fn search_and_rechecks_spend_the_same_window() {
        let start = Instant::now();
        let last = start + Duration::from_secs(60);
        for elapsed in [0, 2, 59] {
            assert_eq!(proposal_deadline(start, start + Duration::from_secs(elapsed)), Some(last));
        }
        assert_eq!(proposal_deadline(start, last), None);
        assert_eq!(proposal_deadline(start, start + WINDOW), None);
    }

    #[test]
    fn expired_before_spawn() {
        let result = output(&mut Command::new("nonexistent"), &[], Instant::now());
        assert!(matches!(result, Err(Failure { error: EvidenceError::TimedOut, .. })));
    }

    #[test]
    fn blocked_recheck_cannot_hold_the_invocation_open() {
        let (release, blocked) = std::sync::mpsc::channel::<()>();
        let start = Instant::now();
        let result = read(Some(start + Duration::from_millis(150)), move || {
            let _ = blocked.recv_timeout(Duration::from_secs(10));
            Ok(())
        });
        drop(release);
        assert!(matches!(result, Err(Failure { error: EvidenceError::TimedOut, .. })));
        assert!(start.elapsed() < Duration::from_secs(5));
    }

    #[test]
    fn inherited_pipes_and_blocked_input_share_the_deadline() {
        for (script, input) in
            [("sleep 30 & exit 0", vec![]), ("sleep 30", vec![0; 2 * 1024 * 1024])]
        {
            let start = Instant::now();
            let result = output(
                Command::new("/bin/sh").args(["-c", script]),
                &input,
                start + Duration::from_millis(150),
            );
            assert!(matches!(result, Err(Failure { error: EvidenceError::TimedOut, .. })));
            assert!(start.elapsed() < Duration::from_secs(5));
        }
    }
}
