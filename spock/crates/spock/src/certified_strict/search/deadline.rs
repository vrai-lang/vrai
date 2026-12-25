//! Bound the child and inherited pipes with one deadline. No process may
//! survive a timed-out search or verifier and write a late reply.
use crate::certified_strict::{Failure, fail};
use spock_report::evidence::EvidenceError;
use std::process::{Command, Output};
use std::time::{Duration, Instant};

fn check(end: Instant) -> Result<(), Failure> {
    if Instant::now() >= end {
        return fail(EvidenceError::TimedOut, "experimental certification deadline");
    }
    Ok(())
}

#[cfg(unix)]
pub(super) fn output(cmd: &mut Command, end: Instant) -> Result<Output, Failure> {
    use crate::certified_strict::malformed;
    use std::io::Read;
    use std::os::unix::process::CommandExt;
    use std::process::Stdio;
    use std::thread;

    fn io_error(error: std::io::Error) -> Failure {
        Failure { error: EvidenceError::Missing, detail: error.to_string() }
    }

    fn read(mut pipe: impl Read) -> std::io::Result<Vec<u8>> {
        let mut buf = Vec::new();
        pipe.read_to_end(&mut buf)?;
        Ok(buf)
    }

    check(end)?;
    let mut child = cmd
        .process_group(0)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(io_error)?;
    thread::scope(|scope| {
        // Do not reap the leader while a descendant might still hold a pipe.
        // Until then the OS cannot reuse its PID for an unrelated group.
        let mut collect = || {
            let (Some(out), Some(err)) = (child.stdout.take(), child.stderr.take()) else {
                return malformed("missing proof process pipes");
            };
            let stdout =
                thread::Builder::new().spawn_scoped(scope, move || read(out)).map_err(io_error)?;
            let stderr =
                thread::Builder::new().spawn_scoped(scope, move || read(err)).map_err(io_error)?;
            loop {
                check(end)?;
                if stdout.is_finished() && stderr.is_finished() {
                    break;
                }
                thread::sleep(Duration::from_millis(5));
            }
            let join_error = |_| std::io::Error::other("proof pipe thread failed");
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
pub(super) fn output(_: &mut Command, _: Instant) -> Result<Output, Failure> {
    fail(EvidenceError::TimedOut, "experimental certification requires process groups")
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;

    #[test]
    fn expired_before_spawn() {
        let result = output(&mut Command::new("nonexistent"), Instant::now());
        assert!(matches!(result, Err(Failure { error: EvidenceError::TimedOut, .. })));
    }

    #[test]
    fn inherited_pipes_share_the_deadline() {
        for script in ["sleep 30 & exit 0", "sleep 30"] {
            let start = Instant::now();
            let result = output(
                Command::new("/bin/sh").args(["-c", script]),
                start + Duration::from_millis(150),
            );
            assert!(matches!(result, Err(Failure { error: EvidenceError::TimedOut, .. })));
            assert!(start.elapsed() < Duration::from_secs(5));
        }
    }
}
