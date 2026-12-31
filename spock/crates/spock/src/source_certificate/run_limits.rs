//! The time and the memory of one run, the binary and everything that it starts together. A run that
//! reaches a limit proves nothing, whatever it had found, and none of its processes outlives it.
//!
//! The checker is the head of a process group of its own, so that one signal reaches every Lean process.
//! The terminal's Ctrl-C does not reach that group, and so the binary passes it on. If the binary dies without
//! a word, check.py notices.
use std::process::{Child, Command, Output};
use std::sync::atomic::{AtomicI32, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::thread;
use std::time::{Duration, Instant};

/// How often the clock is read. Every fifth time the memory is measured as well.
const TICK: Duration = Duration::from_millis(100);
/// How long the processes have to clean up after themselves.
const GRACE: Duration = Duration::from_secs(3);

#[derive(Clone, Copy, Debug)]
pub(super) struct Limits {
    seconds: u32,
    /// In bytes, for all processes of the run together.
    pub(super) memory: u64,
    adjustable: bool,
}

impl Limits {
    pub(super) const PROVE: Self = Self { seconds: 600, memory: 8 << 30, adjustable: false };

    pub(super) fn for_check(seconds: u32, memory: u64) -> Self {
        Self { seconds, memory, adjustable: true }
    }

    /// Rounded up, so that no limit reads as 0.
    fn megabytes(&self) -> u64 {
        self.memory.div_ceil(1 << 20)
    }

    fn reached(&self, amount: std::fmt::Arguments<'_>, option: &str) -> String {
        if self.adjustable {
            format!("not proven: the run reached its limit of {amount} ({option} raises it)")
        } else {
            format!("not proven: the run reached its limit of {amount}")
        }
    }

    fn late(&self) -> String {
        self.reached(format_args!("{} seconds", self.seconds), "--experimental-source-seconds")
    }

    fn large(&self) -> String {
        self.reached(
            format_args!("{} MB of memory", self.megabytes()),
            "--experimental-source-memory",
        )
    }
}

#[derive(Default)]
struct State {
    /// The process group of the checker, while its head is not reaped. Until then no other group can have
    /// this number.
    group: Option<i32>,
    done: bool,
}

/// A run that is being watched. Whoever holds the lock decides how it ends.
pub(super) struct Run {
    limits: Limits,
    begun: Instant,
    /// The time that the run spent on what it does once for every checkout.
    setup: Mutex<Duration>,
    state: Mutex<State>,
    /// The temporary files of the checker. It cannot remove them if it is killed.
    place: tempfile::TempDir,
}

fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
    mutex.lock().unwrap_or_else(PoisonError::into_inner)
}

impl Run {
    /// Watches this process from now on. If a limit is reached, `refuse` gets the reason and the process ends
    /// with the code that it returns.
    pub(super) fn begin(
        limits: Limits,
        refuse: impl FnOnce(String) -> i32 + Send + 'static,
    ) -> anyhow::Result<Arc<Self>> {
        anyhow::ensure!(
            platform::held(None).is_some(),
            "no limit of memory: this system does not say what a process holds"
        );
        let place = tempfile::Builder::new().prefix("spock-source-").tempdir()?;
        let run = Arc::new(Self {
            limits,
            begun: Instant::now(),
            setup: Mutex::default(),
            state: Mutex::default(),
            place,
        });
        platform::listen();
        let watched = Arc::clone(&run);
        thread::Builder::new().name("run-limits".into()).spawn(move || watched.watch(refuse))?;
        Ok(run)
    }

    /// While this file is there, the checker builds its library or one of its programs. That happens once for
    /// every checkout, and its time does not count.
    fn marker(&self) -> std::path::PathBuf {
        self.place.path().join("setup")
    }

    fn spent(&self) -> Duration {
        self.begun.elapsed().saturating_sub(*lock(&self.setup))
    }

    pub(super) fn overdue(&self) -> bool {
        self.spent() >= Duration::from_secs(self.limits.seconds.into())
    }

    fn watch(&self, refuse: impl FnOnce(String) -> i32) {
        let mut last = Instant::now();
        for tick in 0_u64.. {
            thread::sleep(TICK);
            let now = Instant::now();
            if self.marker().exists() {
                *lock(&self.setup) += now - last;
            }
            last = now;
            let group = {
                let state = lock(&self.state);
                if state.done {
                    return;
                }
                state.group
            };
            let signal = CAUGHT.load(Ordering::Relaxed);
            let why = if signal != 0 {
                None
            } else if self.overdue() {
                Some(self.limits.late())
            } else if tick % 5 == 0 {
                match platform::held(group) {
                    Some(bytes) if bytes <= self.limits.memory => continue,
                    Some(_) => Some(self.limits.large()),
                    None => Some("not proven: the memory of the run cannot be measured".into()),
                }
            } else {
                continue;
            };
            // From here on the run cannot end in any other way: `finish` waits for this lock.
            let state = lock(&self.state);
            if state.done {
                return;
            }
            if let Some(group) = state.group {
                platform::stop(group);
            }
            let _ = std::fs::remove_dir_all(self.place.path());
            let code = why.map_or(128 + signal, refuse);
            std::process::exit(code);
        }
    }

    /// Runs the checker with this input. When it has ended, nothing that it started is left.
    pub(super) fn output(&self, command: &mut Command, input: &[u8]) -> anyhow::Result<Output> {
        command
            .env("TMPDIR", self.place.path())
            .env("SPOCK_SOURCE_PARENT", std::process::id().to_string())
            .env("SPOCK_SOURCE_SETUP", self.marker())
            .env("SPOCK_SOURCE_MEMORY_MB", self.limits.megabytes().to_string());
        let mut child = {
            let mut state = lock(&self.state);
            let child = platform::spawn(command)?;
            state.group = i32::try_from(child.id()).ok();
            child
        };
        let read = exchange(&mut child, input);
        // The number stays taken until the head of the group is reaped, so the signal can hit no other group.
        platform::ended(&child);
        let mut state = lock(&self.state);
        let group = state.group.take();
        if let Some(group) = group {
            platform::kill(group);
        }
        let status = child.wait()?;
        drop(state);
        if let Some(group) = group {
            platform::emptied(group);
        }
        Ok(Output { status, stdout: read?, stderr: Vec::new() })
    }

    /// The end of a run within its limits, or the reason that it proved nothing. If the watcher was first, this
    /// does not return.
    pub(super) fn finish(&self) -> Result<(), String> {
        let mut state = lock(&self.state);
        state.done = true;
        // The watcher shares the run, so nothing drops it before the process ends.
        let _ = std::fs::remove_dir_all(self.place.path());
        if self.overdue() { Err(self.limits.late()) } else { Ok(()) }
    }

    #[cfg(test)]
    fn place(&self) -> &std::path::Path {
        self.place.path()
    }
}

fn exchange(child: &mut Child, input: &[u8]) -> std::io::Result<Vec<u8>> {
    use std::io::{Error, Read as _, Write as _};
    let (Some(mut stdin), Some(mut stdout)) = (child.stdin.take(), child.stdout.take()) else {
        return Err(Error::other("checker pipes"));
    };
    let sent = stdin.write_all(input);
    drop(stdin);
    let mut said = Vec::new();
    stdout.read_to_end(&mut said)?;
    sent.map(|()| said)
}

/// The signal that asked this process to end, or 0. A handler can do no more than note it.
static CAUGHT: AtomicI32 = AtomicI32::new(0);

#[cfg(unix)]
mod platform {
    use super::{CAUGHT, Child, Command, Duration, GRACE, Instant, Ordering, thread};
    use std::os::unix::process::CommandExt as _;

    extern "C" fn note(signal: libc::c_int) {
        CAUGHT.store(signal, Ordering::Relaxed);
    }

    /// Ends the run in order when the user or the system asks for it. One that is ignored stays so.
    pub(super) fn listen() {
        for signal in [libc::SIGINT, libc::SIGTERM, libc::SIGHUP] {
            // SAFETY: `note` only stores to an atomic, which a handler may do.
            unsafe {
                let handler = note as extern "C" fn(libc::c_int);
                if libc::signal(signal, handler as libc::sighandler_t) == libc::SIG_IGN {
                    libc::signal(signal, libc::SIG_IGN);
                }
            }
        }
    }

    pub(super) fn spawn(command: &mut Command) -> std::io::Result<Child> {
        command.process_group(0).spawn()
    }

    /// Waits for the end of the process and leaves it to be reaped.
    pub(super) fn ended(child: &Child) {
        // SAFETY: `siginfo_t` is plain data that the call fills in, and the child is ours and not reaped.
        unsafe {
            let mut info: libc::siginfo_t = std::mem::zeroed();
            while libc::waitid(
                libc::P_PID,
                child.id(),
                &raw mut info,
                libc::WEXITED | libc::WNOWAIT,
            ) != 0
                && std::io::Error::last_os_error().raw_os_error() == Some(libc::EINTR)
            {}
        }
    }

    /// Sends a signal to a group that [`spawn`] made. False if nobody is in it any more. If all that are left are
    /// about to end, macOS refuses the signal, and that is another error.
    fn signal(group: i32, signal: libc::c_int) -> bool {
        // SAFETY: the group is headed by a child of ours, so it is neither ours nor anybody else's.
        group > 1
            && (unsafe { libc::killpg(group, signal) } == 0
                || std::io::Error::last_os_error().raw_os_error() != Some(libc::ESRCH))
    }

    pub(super) fn kill(group: i32) {
        signal(group, libc::SIGKILL);
    }

    /// Waits until the killed group has no process, which can take a moment if one had much memory. This only asks,
    /// so it does no harm if the number belongs to another group by now.
    pub(super) fn emptied(group: i32) {
        let begun = Instant::now();
        while signal(group, 0) && begun.elapsed() < GRACE {
            thread::sleep(Duration::from_millis(5));
        }
    }

    /// Ends every process of the group: first with a word, so that they remove their files, then without.
    pub(super) fn stop(group: i32) {
        signal(group, libc::SIGTERM);
        let begun = Instant::now();
        loop {
            // SAFETY: this only reaps our own child. The process ends without another look at it.
            unsafe { libc::waitpid(group, std::ptr::null_mut(), libc::WNOHANG) };
            let kind = if begun.elapsed() < GRACE { 0 } else { libc::SIGKILL };
            if !signal(group, kind) || begun.elapsed() > 4 * GRACE {
                return;
            }
            thread::sleep(Duration::from_millis(20));
        }
    }

    /// The bytes that this process and the group hold and share with no file. Lean maps its library into every
    /// process, so the sizes that `ps` shows count that many times. None if not even this process can be measured.
    pub(super) fn held(group: Option<i32>) -> Option<u64> {
        let own = i32::try_from(std::process::id()).ok().and_then(memory::of)?;
        // A process that has just ended holds nothing.
        let others = group.map(memory::members).unwrap_or_default();
        Some(others.into_iter().filter_map(memory::of).fold(own, u64::saturating_add))
    }

    #[cfg(target_os = "macos")]
    mod memory {
        pub(super) fn members(group: i32) -> Vec<i32> {
            let mut pids = vec![0_i32; 4096];
            let size = i32::try_from(std::mem::size_of_val(&pids[..])).unwrap_or(0);
            // SAFETY: the buffer has the size that is given with it.
            let count = unsafe { libc::proc_listpgrppids(group, pids.as_mut_ptr().cast(), size) };
            pids.truncate(usize::try_from(count).unwrap_or(0));
            pids.retain(|pid| *pid > 0);
            pids
        }

        pub(super) fn of(pid: i32) -> Option<u64> {
            // SAFETY: the flavor and the buffer belong together.
            unsafe {
                let mut info: libc::rusage_info_v2 = std::mem::zeroed();
                let done = libc::proc_pid_rusage(pid, libc::RUSAGE_INFO_V2, (&raw mut info).cast());
                (done == 0).then_some(info.ri_phys_footprint)
            }
        }
    }

    #[cfg(not(target_os = "macos"))]
    mod memory {
        /// The group is the third field after the name, which may have spaces and brackets.
        fn group_of(stat: &str) -> Option<i32> {
            stat.rsplit_once(')')?.1.split_whitespace().nth(2)?.parse().ok()
        }

        pub(super) fn members(group: i32) -> Vec<i32> {
            let Ok(all) = std::fs::read_dir("/proc") else { return Vec::new() };
            all.flatten()
                .filter_map(|entry| entry.file_name().to_str()?.parse().ok())
                .filter(|pid: &i32| {
                    let stat = std::fs::read_to_string(format!("/proc/{pid}/stat"));
                    stat.is_ok_and(|stat| group_of(&stat) == Some(group))
                })
                .collect()
        }

        pub(super) fn of(pid: i32) -> Option<u64> {
            let status = std::fs::read_to_string(format!("/proc/{pid}/status")).ok()?;
            let kilobytes = status.lines().filter_map(|line| {
                let (name, rest) = line.split_once(':')?;
                ["RssAnon", "RssShmem", "VmSwap"].contains(&name).then_some(())?;
                rest.split_whitespace().next()?.parse::<u64>().ok()
            });
            let mut kilobytes = kilobytes.peekable();
            kilobytes.peek()?;
            Some(kilobytes.sum::<u64>() << 10)
        }
    }
}

#[cfg(not(unix))]
mod platform {
    use super::{Child, Command};

    pub(super) fn listen() {}

    pub(super) fn spawn(command: &mut Command) -> std::io::Result<Child> {
        command.spawn()
    }

    pub(super) fn ended(_: &Child) {}

    pub(super) fn kill(_: i32) {}

    pub(super) fn emptied(_: i32) {}

    pub(super) fn stop(_: i32) {}

    /// Without process groups there is no run ([`super::Run::begin`]).
    pub(super) fn held(_: Option<i32>) -> Option<u64> {
        None
    }
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;

    fn run(seconds: u32) -> Arc<Run> {
        let limits = Limits::for_check(seconds, 1 << 40);
        Run::begin(limits, |why| panic!("{why}")).unwrap()
    }

    #[test]
    fn kernel_proof_limits_do_not_suggest_check_options() {
        assert_eq!(Limits::PROVE.late(), "not proven: the run reached its limit of 600 seconds");
        assert_eq!(
            Limits::PROVE.large(),
            "not proven: the run reached its limit of 8192 MB of memory"
        );
        let check = Limits::for_check(600, 8 << 30);
        assert!(check.late().contains("--experimental-source-seconds"));
        assert!(check.large().contains("--experimental-source-memory"));
    }

    #[test]
    fn a_run_that_ends_past_its_time_has_proved_nothing() {
        let early = run(600);
        assert_eq!(early.finish(), Ok(()));
        // The watcher of this one never looks at the clock before it ends.
        let late = Run {
            limits: Limits::for_check(1, 0),
            begun: Instant::now().checked_sub(Duration::from_secs(2)).unwrap(),
            setup: Mutex::default(),
            state: Mutex::default(),
            place: tempfile::tempdir().unwrap(),
        };
        assert!(
            late.finish()
                .unwrap_err()
                .starts_with("not proven: the run reached its limit of 1 seconds")
        );
        *lock(&late.setup) = Duration::from_secs(2);
        assert_eq!(late.finish(), Ok(()), "the time of the setup does not count");
    }

    #[test]
    fn the_memory_of_the_children_counts() {
        let own = platform::held(None).unwrap();
        let mut command = Command::new("python3");
        command.args([
            "-c",
            "import sys; x = bytearray(b'x' * (200 << 20)); print(flush=True); sys.stdin.read()",
        ]);
        command.stdin(std::process::Stdio::piped()).stdout(std::process::Stdio::piped());
        let mut child = platform::spawn(&mut command).unwrap();
        let mut line = [0];
        std::io::Read::read_exact(child.stdout.as_mut().unwrap(), &mut line).unwrap();
        let group = i32::try_from(child.id()).unwrap();
        let both = platform::held(Some(group)).unwrap();
        platform::stop(group);
        // It is reaped already, so this can only fail.
        assert!(child.wait().is_err());
        assert!(both > own + (150 << 20), "{own} {both}");
    }

    #[test]
    fn a_process_that_the_checker_leaves_behind_is_ended() {
        let run = run(600);
        // It has much memory, so it is not gone at once when it is killed.
        let left = "import sys, time; x = bytearray(b'x' * (400 << 20)); print('there', file=sys.stderr, flush=True); time.sleep(600)";
        let head = format!(
            "import subprocess, sys; sys.stdin.read()\n\
             child = subprocess.Popen([sys.executable, '-c', {left:?}], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE)\n\
             child.stderr.readline(); print(child.pid)"
        );
        let mut command = Command::new("python3");
        command.args(["-c", &head]);
        command.stdin(std::process::Stdio::piped()).stdout(std::process::Stdio::piped());
        let output = run.output(&mut command, b"").unwrap();
        let pid: i32 = String::from_utf8(output.stdout).unwrap().trim().parse().unwrap();
        // A zombie has ended and holds nothing. Its parent has to reap it, and the first process of some containers
        // never does. This is read at once and before the signal: one that is still dying must not pass for one.
        let zombie = std::fs::read_to_string(format!("/proc/{pid}/stat")).is_ok_and(|stat| {
            stat.rsplit_once(')').is_some_and(|(_, rest)| rest.starts_with(" Z "))
        });
        // SAFETY: signal 0 only asks whether the process is there.
        let there = unsafe { libc::kill(pid, 0) } == 0;
        assert!(zombie || !there, "{pid} is still there");
        assert!(run.place().exists());
        assert_eq!(run.finish(), Ok(()));
    }
}
