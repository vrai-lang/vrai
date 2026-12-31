//! Pinned, one-shot transport. No verdict sink, fallback or caller pin.
//! The package authenticates the CLI and loader separately. The executable
//! image is sealed before hashing and stays open through execution.
use super::input::{Request, Snapshot, Unsupported, route};
use anyhow::{Context, Result, bail, ensure};
use serde::{Deserialize, Serialize};
use serde_json::{Value, value::RawValue};
use spock_engine::trace::{Outcome as Replay, Session};
use spock_ir::{Event, Program, Seen, Ty, Value as IrValue};
use std::cell::Cell;
#[cfg(any(target_os = "linux", test))]
use std::io::Read;
use std::time::{Duration, Instant};

#[path = "../../examples/trace_values/collections.rs"]
mod collections;

const REPLY: usize = 16 << 20;
const STATEMENT: &str = "SourceStatementV11.Claim";

#[derive(Debug)]
pub(super) enum Error {
    Source(String),
    Unsupported(String),
    Setup(String),
    Identity,
    Timeout,
    Transport(String),
    Cleanup(String),
}

#[must_use]
pub(super) struct Validated {
    id: String,
    model: String,
    version: u8,
    checker: &'static str,
    raw: Box<RawValue>,
    result: Finding,
}

struct Labels {
    scope: Value,
    duties: Vec<Value>,
}

enum Finding {
    Safe(Labels, usize),
    Violation(Labels, &'static str, Option<usize>, Vec<Box<RawValue>>),
    Refused(&'static str, String),
}

pub(super) enum Outcome<'a> {
    Safe { states: usize },
    Violation { failure: &'static str, slot: Option<usize>, trace: &'a [Box<RawValue>] },
    Refused { kind: &'static str, reason: &'a str },
}

impl Validated {
    pub(super) fn request_id(&self) -> &str {
        &self.id
    }
    pub(super) fn model(&self) -> &str {
        &self.model
    }
    pub(super) fn schema_version(&self) -> u8 {
        self.version
    }
    pub(super) fn checker_sha256(&self) -> &str {
        self.checker
    }
    pub(super) fn reply(&self) -> &RawValue {
        &self.raw
    }
    pub(super) fn outcome(&self) -> Outcome<'_> {
        match &self.result {
            Finding::Safe(_, states) => Outcome::Safe { states: *states },
            Finding::Violation(_, failure, slot, trace) => {
                Outcome::Violation { failure, slot: *slot, trace }
            }
            Finding::Refused(kind, reason) => Outcome::Refused { kind, reason },
        }
    }
    fn labels(&self) -> Option<&Labels> {
        match &self.result {
            Finding::Safe(labels, _) | Finding::Violation(labels, ..) => Some(labels),
            Finding::Refused(..) => None,
        }
    }
    pub(super) fn scope(&self) -> Option<&Value> {
        Some(&self.labels()?.scope)
    }
    pub(super) fn duties(&self) -> Option<&[Value]> {
        Some(&self.labels()?.duties)
    }
}

fn transport(e: impl std::fmt::Display) -> Error {
    Error::Transport(format!("{e:#}"))
}

fn remaining(deadline: Instant) -> Result<Duration, Error> {
    deadline.checked_duration_since(Instant::now()).ok_or(Error::Timeout)
}

pub(super) fn run(entry: &str, model: &str) -> Result<Validated, Error> {
    let start = Instant::now();
    let snapshot = Snapshot::read(entry, model).map_err(|e| Error::Source(format!("{e:#}")))?;
    let request =
        snapshot.request(entry, model).map_err(|error| match error.downcast::<Unsupported>() {
            Ok(Unsupported(reason)) => Error::Unsupported(reason),
            Err(error) => transport(error),
        })?;
    let deadline = start + Duration::from_millis(request.limits.timeout_ms);
    let wire = snapshot.frame(&request).map_err(transport)?;
    remaining(deadline)?;
    let delivery = launch(wire, deadline)?;
    let result = delivery.validate(&request).map_err(transport)?;
    let raw = serde_json::from_slice(&delivery.body).map_err(transport)?;
    snapshot.unchanged().map_err(transport)?;
    remaining(deadline)?;
    Ok(Validated {
        raw,
        id: request.request_id,
        version: request.schema_version,
        model: request.model,
        checker: delivery.checker,
        result,
    })
}

#[cfg(not(target_os = "linux"))]
fn launch(_: Vec<u8>, _: Instant) -> Result<Delivery, Error> {
    Err(Error::Setup("sealed checker requires Linux".into()))
}

#[cfg(target_os = "linux")]
fn launch(wire: Vec<u8>, deadline: Instant) -> Result<Delivery, Error> {
    let path = std::env::current_exe()
        .map_err(|e| Error::Setup(e.to_string()))?
        .with_file_name("vrai-checker");
    linux::Image::pin(&path)?.run(wire, deadline)
}

#[cfg(any(target_os = "linux", test))]
fn read_reply(mut stdout: impl Read) -> Result<Vec<u8>> {
    let mut header = [0; 4];
    stdout.read_exact(&mut header).context("truncated reply header")?;
    let size = u32::from_be_bytes(header) as usize;
    ensure!(size <= REPLY, "reply too large");
    let mut body = vec![0; size];
    stdout.read_exact(&mut body).context("truncated reply")?;
    let mut extra = Vec::new();
    stdout.take(4).read_to_end(&mut extra)?;
    ensure!(extra.len() != 4, "second reply header");
    ensure!(extra.is_empty(), "trailing reply bytes");
    Ok(body)
}

struct Delivery {
    status: i32,
    body: Vec<u8>,
    checker: &'static str,
}

#[cfg(target_os = "linux")]
mod linux {
    use super::{Delivery, Error, REPLY, read_reply, remaining, transport};
    use crate::compiled::input::Stamp;
    use sha2::{Digest, Sha256};
    use std::fs::{self, File};
    use std::io::{self, Read, Seek, Write};
    use std::os::fd::{AsRawFd, FromRawFd};
    use std::os::unix::{fs::OpenOptionsExt, process::CommandExt};
    use std::path::Path;
    use std::process::{Child, Command, Stdio};
    use std::time::{Duration, Instant};

    const IMAGE_LIMIT: u64 = 512 << 20;
    const SEALS: i32 =
        libc::F_SEAL_SEAL | libc::F_SEAL_WRITE | libc::F_SEAL_GROW | libc::F_SEAL_SHRINK;

    pub(super) struct Image<'a> {
        path: &'a Path,
        stamp: Stamp,
        file: File,
        digest: &'static str,
    }

    fn setup(e: io::Error) -> Error {
        Error::Setup(e.to_string())
    }
    fn cleanup(e: io::Error) -> Error {
        Error::Cleanup(e.to_string())
    }

    impl<'a> Image<'a> {
        pub(super) fn pin(path: &'a Path) -> Result<Self, Error> {
            let digest = option_env!("VRAI_CHECKER_SHA256").ok_or(Error::Identity)?;
            if digest.len() != 64 || !digest.bytes().all(|b| matches!(b,b'0'..=b'9'|b'a'..=b'f')) {
                return Err(Error::Identity);
            }
            let input = File::options()
                .read(true)
                .custom_flags(libc::O_NOFOLLOW | libc::O_NONBLOCK)
                .open(path)
                .map_err(setup)?;
            let stamp = Stamp::read(input.metadata().map_err(setup)?).map_err(setup)?;
            // SAFETY: static NUL-terminated name. On success the new fd is ours alone.
            let fd = unsafe {
                libc::memfd_create(
                    c"vrai-checker".as_ptr(),
                    libc::MFD_ALLOW_SEALING | libc::MFD_CLOEXEC,
                )
            };
            if fd < 0 {
                return Err(setup(io::Error::last_os_error()));
            }
            // SAFETY: success above transfers the unique descriptor to File.
            let mut file = unsafe { File::from_raw_fd(fd) };
            if fd < 3 {
                return Err(Error::Setup("missing standard descriptor".into()));
            }
            if io::copy(&mut input.take(IMAGE_LIMIT + 1), &mut file).map_err(setup)? > IMAGE_LIMIT {
                return Err(Error::Setup("checker too large".into()));
            }
            // SAFETY: file owns fd throughout. Both fcntl commands take integer arguments.
            if unsafe { libc::fcntl(fd, libc::F_ADD_SEALS, SEALS) } < 0
                || unsafe { libc::fcntl(fd, libc::F_GET_SEALS) } != SEALS
            {
                return Err(Error::Setup("cannot seal checker".into()));
            }
            file.rewind().map_err(setup)?;
            let mut hash = Sha256::new();
            io::copy(&mut file, &mut hash).map_err(setup)?;
            if format!("{:x}", hash.finalize()) != digest {
                return Err(Error::Identity);
            }
            Ok(Self { path, stamp, file, digest })
        }

        fn unchanged(&self) -> Result<(), Error> {
            let now = fs::symlink_metadata(self.path)
                .and_then(Stamp::read)
                .map_err(|_| Error::Identity)?;
            if now != self.stamp {
                return Err(Error::Identity);
            }
            Ok(())
        }

        pub(super) fn run(self, wire: Vec<u8>, deadline: Instant) -> Result<Delivery, Error> {
            self.run_in(wire, deadline, tempfile::tempdir().map_err(setup)?)
        }

        fn run_in(
            self,
            wire: Vec<u8>,
            deadline: Instant,
            home: tempfile::TempDir,
        ) -> Result<Delivery, Error> {
            let delivered = self.execute(home.path(), &wire, deadline);
            home.close().map_err(cleanup)?;
            self.unchanged()?;
            delivered
        }

        fn execute(&self, home: &Path, wire: &[u8], deadline: Instant) -> Result<Delivery, Error> {
            // Even after the last metadata check a rename cannot redirect exec:
            // the inherited descriptor refers to the sealed, hashed ELF.
            let mut cmd = Command::new(format!("/proc/self/fd/{}", self.file.as_raw_fd()));
            cmd.env_clear()
                .env("HOME", home)
                .current_dir(home)
                .process_group(0)
                .stdin(Stdio::piped())
                .stdout(Stdio::piped())
                .stderr(Stdio::piped());
            self.unchanged()?;
            remaining(deadline)?;
            let mut child = cmd.spawn().map_err(setup)?;
            let result = exchange(&mut child, wire, deadline);
            // No pipe threads to detach. Keep the leader unreaped until the
            // whole process group has been signalled, including on timeout.
            let status = finish(&mut child)?;
            let (bytes, stderr) = result?;
            if stderr != 0 {
                return Err(Error::Transport("checker stderr".into()));
            }
            let status = status.code().ok_or_else(|| Error::Transport("checker killed".into()))?;
            let body = read_reply(&bytes[..]).map_err(transport)?;
            Ok(Delivery { body, status, checker: self.digest })
        }
    }

    fn finish(child: &mut Child) -> Result<std::process::ExitStatus, Error> {
        let group = -(child.id() as libc::pid_t);
        // SAFETY: spawn created this process group and the owned Child
        // has not been reaped. A zombie group leader may already be gone.
        let killed = unsafe { libc::kill(group, libc::SIGKILL) };
        let why = io::Error::last_os_error();
        let failed = killed < 0 && why.raw_os_error() != Some(libc::ESRCH);
        if failed {
            let _ = child.kill();
        }
        let exit = child.wait().map_err(cleanup)?;
        if failed {
            return Err(cleanup(why));
        }
        // SAFETY: signal 0 only checks group existence.
        if unsafe { libc::kill(group, 0) } == 0
            || io::Error::last_os_error().raw_os_error() != Some(libc::ESRCH)
        {
            return Err(Error::Cleanup("checker group remains".into()));
        }
        Ok(exit)
    }

    fn exited(child: &Child) -> Result<bool, Error> {
        let mut info = std::mem::MaybeUninit::<libc::siginfo_t>::zeroed();
        // SAFETY: writable siginfo_t, initialized to zero for WNOHANG.
        // WNOWAIT observes status without releasing the process group ID.
        let rc = unsafe {
            libc::waitid(
                libc::P_PID,
                child.id(),
                info.as_mut_ptr(),
                libc::WEXITED | libc::WNOHANG | libc::WNOWAIT,
            )
        };
        if rc < 0 {
            let err = io::Error::last_os_error();
            if err.kind() == io::ErrorKind::Interrupted {
                return Ok(false);
            }
            return Err(transport(err));
        }
        // SAFETY: successful waitid initialized the exit record or left pid zero.
        Ok(unsafe { info.assume_init().si_pid() } != 0)
    }

    fn nonblocking(pipe: &impl AsRawFd) -> Result<(), Error> {
        // SAFETY: these are exclusively owned anonymous pipes.
        if unsafe { libc::fcntl(pipe.as_raw_fd(), libc::F_SETFL, libc::O_NONBLOCK) } < 0 {
            return Err(transport(io::Error::last_os_error()));
        }
        Ok(())
    }

    fn drain(
        reader: &mut impl Read,
        bytes: &mut Vec<u8>,
        max: usize,
        label: &str,
    ) -> Result<bool, Error> {
        let mut buf = [0; 16384];
        match reader.read(&mut buf) {
            Ok(0) => Ok(true),
            Ok(n) if n > max - bytes.len() => Err(Error::Transport(label.into())),
            Ok(n) => {
                bytes.extend_from_slice(&buf[..n]);
                Ok(false)
            }
            Err(e)
                if matches!(e.kind(), io::ErrorKind::WouldBlock | io::ErrorKind::Interrupted) =>
            {
                Ok(false)
            }
            Err(e) => Err(transport(e)),
        }
    }

    fn exchange(
        child: &mut Child,
        mut wire: &[u8],
        deadline: Instant,
    ) -> Result<(Vec<u8>, usize), Error> {
        let mut input = child.stdin.take();
        let mut out = child.stdout.take().ok_or_else(|| transport("stdout"))?;
        let mut err = child.stderr.take().ok_or_else(|| transport("stderr"))?;
        nonblocking(input.as_ref().ok_or_else(|| transport("stdin"))?)?;
        nonblocking(&out)?;
        nonblocking(&err)?;
        let mut bytes = Vec::new();
        let mut errors = Vec::new();
        let mut out_done = false;
        let mut err_done = false;
        loop {
            let left = remaining(deadline)?;
            let before = (wire.len(), bytes.len(), errors.len());
            if let Some(pipe) = &mut input {
                match pipe.write(wire) {
                    Ok(0) => return Err(transport("short request write")),
                    Ok(n) => wire = &wire[n..],
                    Err(e)
                        if matches!(
                            e.kind(),
                            io::ErrorKind::WouldBlock | io::ErrorKind::Interrupted
                        ) => {}
                    Err(e) => return Err(transport(e)),
                }
                if wire.is_empty() {
                    input = None;
                }
            }
            out_done = out_done || drain(&mut out, &mut bytes, REPLY + 8, "reply too large")?;
            err_done = err_done || drain(&mut err, &mut errors, 4096, "stderr too large")?;
            if out_done && err_done && input.is_none() && exited(child)? {
                return Ok((bytes, errors.len()));
            }
            if before == (wire.len(), bytes.len(), errors.len()) {
                std::thread::sleep(left.min(Duration::from_millis(1)));
            }
        }
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use std::os::unix::fs::FileExt;

        #[test]
        #[ignore = "requires the separately pinned Rust fixture"]
        fn swap_after_verification() -> anyhow::Result<()> {
            let dir = tempfile::tempdir()?;
            let path = dir.path().join("vrai-checker");
            let replacement = dir.path().join("other");
            fs::copy(std::env::current_exe()?.with_file_name("vrai-checker"), &path)?;
            let image = Image::pin(&path).unwrap();
            for err in
                [image.file.write_at(b"!", 0).unwrap_err(), image.file.set_len(0).unwrap_err()]
            {
                assert_eq!(err.raw_os_error(), Some(libc::EPERM));
            }
            fs::write(&replacement, b"different image")?;
            fs::rename(replacement, &path)?;
            let attempt = image.run(vec![0; 4], Instant::now() + Duration::from_secs(5));
            assert!(matches!(attempt, Err(Error::Identity)));
            assert!(matches!(Image::pin(&path), Err(Error::Identity)));
            println!(
                "REFUSED exchange after hashing and wrong embedded digest, sealed writes EPERM"
            );
            Ok(())
        }

        #[test]
        #[ignore = "requires the separately pinned Rust fixture"]
        fn cleanup_error_wins_after_success() -> anyhow::Result<()> {
            let parent = tempfile::tempdir()?;
            let home = tempfile::tempdir_in(&parent)?;
            let obstacle = home.path().to_owned();
            let path = std::env::current_exe()?.with_file_name("vrai-checker");
            let image = Image::pin(&path).unwrap();
            let entry = super::super::tests::copy_import(parent.path(), "cleanup")?;
            let snap = super::super::Snapshot::read(&entry, "below_ok")?;
            let req = snap.request(&entry, "below_ok")?;
            let delivered =
                image.run_in(snap.frame(&req)?, Instant::now() + Duration::from_secs(5), home);
            assert!(matches!(delivered,Err(Error::Cleanup(ref why)) if !why.is_empty()));
            let sent = Delivery { body: fs::read(obstacle)?, status: 0, checker: "fixture" };
            assert!(matches!(sent.validate(&req)?, super::super::Finding::Safe(_, 2)));
            Ok(())
        }
    }
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Envelope {
    schema_version: u8,
    request_id: String,
    model: String,
    statement: String,
    outcome: WireOutcome,
}

#[derive(Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
enum WireOutcome {
    Refused(#[serde(deserialize_with = "object")] Refusal),
    AcceptedSafe(#[serde(deserialize_with = "object")] Safe),
    AcceptedViolation(#[serde(deserialize_with = "object")] Violation),
}

#[derive(Deserialize, Serialize, Debug, PartialEq)]
#[serde(rename_all = "snake_case")]
enum Kind {
    Unsupported,
    Invalid,
    Exhausted,
}

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
struct Refusal {
    #[serde(deserialize_with = "string_tag")]
    kind: Kind,
    reason: String,
}

#[derive(Serialize, Deserialize, PartialEq, Debug)]
#[serde(rename_all = "snake_case")]
enum Tag {
    Step,
    Range,
    Deadlock,
}

#[derive(Serialize, Deserialize, PartialEq, Debug)]
#[serde(rename_all = "snake_case")]
enum Predicate {
    Invariant,
    Terminal,
}

#[derive(Serialize, Deserialize, PartialEq, Debug)]
#[serde(untagged)]
enum Duty {
    Named(#[serde(deserialize_with = "string_tag")] Tag),
    At(#[serde(deserialize_with = "string_tag")] Predicate, usize),
}

impl From<&Duty> for route::Duty {
    fn from(value: &Duty) -> Self {
        match value {
            Duty::Named(Tag::Step) => Self::Step,
            Duty::Named(Tag::Range) => Self::Range,
            Duty::Named(Tag::Deadlock) => Self::Deadlock,
            Duty::At(Predicate::Invariant, i) => Self::Invariant(*i),
            Duty::At(Predicate::Terminal, i) => Self::Terminal(*i),
        }
    }
}

// Serde also accepts unit variants written as objects, and structs as
// positional arrays. The protocol permits neither at these boundaries.
fn string_tag<'de, D, T>(d: D) -> Result<T, D::Error>
where
    D: serde::Deserializer<'de>,
    T: serde::de::DeserializeOwned,
{
    serde_json::from_value(Value::String(String::deserialize(d)?)).map_err(serde::de::Error::custom)
}

#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Key {
    Constraints,
    StepConstraints,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Label {
    #[serde(deserialize_with = "string_tag")]
    key: Key,
    position: usize,
    method: String,
}

#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum FilterKind {
    FullConstrained,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Filters {
    #[serde(deserialize_with = "string_tag")]
    kind: FilterKind,
    #[serde(deserialize_with = "objects")]
    filters: Vec<Label>,
}

#[derive(Serialize)]
#[serde(rename_all = "snake_case")]
enum Scope {
    Full,
    #[serde(untagged)]
    Filtered(Filters),
}

impl<'de> Deserialize<'de> for Scope {
    fn deserialize<D: serde::Deserializer<'de>>(d: D) -> Result<Self, D::Error> {
        let raw = WireValue::deserialize(d)?;
        if raw.0.get().starts_with('"') {
            use serde::de::Error;
            let name: String = serde_json::from_str(raw.0.get()).map_err(D::Error::custom)?;
            if name != "full" {
                return Err(D::Error::custom("unknown scope"));
            }
            Ok(Self::Full)
        } else {
            raw.object().map(Self::Filtered).map_err(serde::de::Error::custom)
        }
    }
}

impl Scope {
    fn projection(&self) -> route::Scope {
        match self {
            Self::Full => route::Scope::Full,
            Self::Filtered(f) => route::Scope::FullConstrained(
                f.filters
                    .iter()
                    .map(|l| route::Label {
                        key: match l.key {
                            Key::Constraints => route::Listing::Constraints,
                            Key::StepConstraints => route::Listing::StepConstraints,
                        },
                        position: l.position,
                        method: l.method.clone(),
                    })
                    .collect(),
            ),
        }
    }
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Safe {
    scope: Scope,
    duties: Vec<Duty>,
    states: usize,
}

#[derive(Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Failure {
    Step,
    Fault,
    False,
    Deadlock,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Violation {
    scope: Scope,
    duties: Vec<Duty>,
    #[serde(deserialize_with = "objects")]
    trace: Vec<Constructor>,
    #[serde(deserialize_with = "string_tag")]
    failure: Failure,
    #[serde(deserialize_with = "Option::deserialize")]
    slot: Option<usize>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Constructor {
    k: u32,
    a: Vec<WireValue>,
}

// Raw JSON preserves all 37 base-128 digits without a serde_json::Value
// or an untagged enum buffering a wide integer as an f64.
#[derive(Serialize, Deserialize)]
#[serde(transparent)]
struct WireValue(Box<RawValue>);

fn object<'de, D, T>(d: D) -> Result<T, D::Error>
where
    D: serde::Deserializer<'de>,
    T: serde::de::DeserializeOwned,
{
    WireValue::deserialize(d)?.object().map_err(serde::de::Error::custom)
}

fn objects<'de, D: serde::Deserializer<'de>, T: serde::de::DeserializeOwned>(
    d: D,
) -> Result<Vec<T>, D::Error> {
    Vec::<WireValue>::deserialize(d)?
        .iter()
        .map(|s| s.object().map_err(serde::de::Error::custom))
        .collect()
}

// V11Core.ratTag = 2^189 + floor(n * 2^126 / d). Start with the
// Euclidean integer part, then shift in 126 fractional bits. Two
// base-10^30 limbs suffice for the entire nonnegative 190-bit tag.
fn rational_tag(r: spock_ir::Rational) -> String {
    const BASE: i128 = 10i128.pow(30);
    let (n, d) = (i128::from(r.num()), i128::from(r.den()));
    let mut rem = n.rem_euclid(d);
    let (mut high, mut low) = (0i128, (1i128 << 63) + n.div_euclid(d));
    for _ in 0..126 {
        rem *= 2;
        low = low * 2 + rem / d;
        rem %= d;
        high = high * 2 + low / BASE;
        low %= BASE;
    }
    if high == 0 { low.to_string() } else { format!("{high}{low:030}") }
}

fn fields(p: &Program, args: &[WireValue], types: &[spock_ir::Field]) -> Result<Vec<IrValue>> {
    ensure!(args.len() == types.len(), "wrong trace arity");
    args.iter().zip(types).map(|(v, f)| v.decode(p, f.ty)).collect()
}

impl WireValue {
    fn object<T: serde::de::DeserializeOwned>(&self) -> Result<T> {
        ensure!(self.0.get().starts_with('{'), "expected JSON object");
        Ok(serde_json::from_str(self.0.get())?)
    }

    fn rational(&self) -> Result<IrValue> {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct Exact {
            k: Box<RawValue>,
            a: [i64; 2],
        }
        let Exact { k, a: [n, d] } = self.object()?;
        let r = spock_ir::Rational::new(n.into(), d.into()).context("invalid rational")?;
        ensure!((r.num(), r.den()) == (n, d), "noncanonical rational");
        ensure!(k.get() == rational_tag(r), "wrong rational tag");
        Ok(IrValue::Rational(r))
    }

    fn decode(&self, p: &Program, ty: Ty) -> Result<IrValue> {
        // The state constructor already consumed the first of Wire.maxDepth's
        // 128 levels. The supervisor separately limits the entire reply.
        let limits = collections::Limits { depth: 127, bytes: REPLY };
        // The collection decoder folds every leaf error into InvalidRational.
        // Preserve the exact cause even for a rational nested in a collection.
        let leaf_error = Cell::new(None);
        let decoded = collections::decode(p, ty, self.0.get(), limits, &|raw| {
            WireValue(raw.to_owned()).rational().map_err(|error| {
                leaf_error.set(Some(error));
                collections::Refusal::InvalidRational.into()
            })
        });
        decoded.map_err(|why| leaf_error.take().unwrap_or_else(|| why.into()))
    }
}

fn event(index: usize, state: Seen) -> Result<Event> {
    Ok(Event {
        line: u32::try_from(index + 1)?,
        state,
        action: None,
        derived: Seen::Unknown,
        stutter: false,
        ops: None,
    })
}

fn session(r: &Request<'_>) -> Result<Session> {
    let p = &r.snapshot.program;
    ensure!(
        p.model.hidden.is_empty()
            && (r.schema_version == 2
                || (p.model.constraints.is_empty() && p.model.step_constraints.is_empty())),
        "unsupported trace projection"
    );
    let options = spock_engine::trace::Options { max_states: r.limits.max_states };
    Session::open_on(p, &options, spock_engine::Backend::Vm).map_err(|outcome| match outcome {
        Replay::Error { message, .. } => anyhow::anyhow!("cannot open trace validator: {message}"),
        other => anyhow::anyhow!("cannot open trace validator: {other:?}"),
    })
}

impl Safe {
    fn validate(&self, r: &Request<'_>) -> Result<()> {
        ensure!((1..=r.limits.max_states).contains(&self.states), "invalid cover size");
        if matches!(self.scope, Scope::Filtered(_)) {
            return self.filtered_initials(r);
        }
        // A v1 safe reply carries no tree. Check for a contradiction in Init
        // or its immediate successors without running an ordinary search.
        // Only the pinned checkBytes execution establishes closure.
        let mut vm = session(r)?;
        for index in 0..2 {
            let n = match vm.push(&event(index, Seen::Unknown)?) {
                Ok(count) => count,
                Err(report) => match report.outcome {
                    Replay::InvariantViolated { .. } => {
                        bail!("safe reply contradicts initial behavior")
                    }
                    _ => bail!("cannot validate initial behavior"),
                },
            };
            ensure!(n > 0 && n <= self.states, "cover smaller than initial behavior");
        }
        Ok(())
    }

    // Count only admitted states against the cover. Probe the *raw* step
    // separately for immediate contradictions, including excluded targets.
    fn filtered_initials(&self, r: &Request<'_>) -> Result<()> {
        let mut vm = session(r)?;
        // Probe all initial observations once, even ones cut from the
        // cover. Only use the admitted ones as sources for the next step.
        ensure!(vm.push(&event(0, Seen::Unknown)?).is_ok(), "cannot confirm raw starts");
        vm.reset();
        let starts = vm
            .initial_states(self.states.saturating_add(1))
            .map_err(|_| anyhow::anyhow!("cannot enumerate admitted starts"))?;
        ensure!(!starts.is_empty(), "no admitted start");
        ensure!(starts.len() <= self.states, "cover smaller than admitted starts");
        let mut seen = std::collections::HashSet::new();
        for start in starts {
            vm.reset();
            seen.insert(serde_json::to_vec(&start.fields)?);
            let init = event(0, Seen::Fields(start.fields.into_iter().map(Seen::Is).collect()))?;
            ensure!(matches!(vm.push(&init), Ok(1)), "cannot confirm admitted start");
            let steps = vm
                .enabled_steps(r.limits.max_states)
                .map_err(|_| anyhow::anyhow!("cannot enumerate admitted successors"))?;
            for step in steps {
                seen.insert(serde_json::to_vec(&step.next_state.fields)?);
            }
            ensure!(seen.len() <= self.states, "cover smaller than admitted behavior");
            if let Err(report) = vm.push(&event(1, Seen::Unknown)?) {
                match report.outcome {
                    Replay::InvariantViolated { .. } => {
                        bail!("safe reply contradicts initial behavior")
                    }
                    _ => bail!("cannot validate initial behavior"),
                }
            }
        }
        Ok(())
    }
}

impl Violation {
    fn validate(&self, r: &Request<'_>) -> Result<()> {
        let p = &r.snapshot.program;
        let n = self.trace.len();
        ensure!(
            n > 0 && n <= r.limits.max_states && n - 1 <= r.limits.max_steps,
            "invalid trace length"
        );
        let mut vm = session(r)?;
        let mut events = Vec::with_capacity(n);
        for (i, s) in self.trace.iter().enumerate() {
            ensure!(s.k == 0, "invalid state constructor");
            let args = fields(p, &s.a, p.state_fields())?;
            // Raw trace matching doesn't enforce filters. Enumerate from the
            // exact preceding observation, never from an aggregate frontier.
            if matches!(self.scope, Scope::Filtered(_)) {
                if i == 0 {
                    let starts = vm
                        .initial_states(r.limits.max_states)
                        .map_err(|_| anyhow::anyhow!("cannot enumerate admitted starts"))?;
                    ensure!(starts.iter().any(|s| s.fields == args), "unconfirmed admitted start");
                } else {
                    let steps = vm
                        .enabled_steps(r.limits.max_states)
                        .map_err(|_| anyhow::anyhow!("cannot enumerate admitted successors"))?;
                    ensure!(
                        steps.iter().any(|s| s.next_state.fields == args),
                        "unconfirmed admitted edge"
                    );
                }
            }
            let observed = event(i, Seen::Fields(args.into_iter().map(Seen::Is).collect()))?;
            if i + 1 < n && matches!(self.scope, Scope::Filtered(_)) {
                ensure!(matches!(vm.push(&observed), Ok(1)), "unconfirmed trace prefix");
            }
            events.push(observed);
        }
        // Observe every field at every step. A partial match, an earlier
        // violation, a different predicate or an unrecognized fault is not
        // corroboration of the claimed endpoint.
        let trace = spock_ir::Trace { events, ..Default::default() };
        let report = vm.validate(&trace);
        // The trace engine permits implicit stuttering. A concrete witness
        // must name one actual transition per pair of observations.
        ensure!(
            report
                .outcome
                .behavior()
                .iter()
                .enumerate()
                .all(|(i, m)| { m.event == Some(i) && m.state.action.is_some() == (i != 0) }),
            "unrecorded trace step"
        );
        match (&self.failure, self.slot, report.outcome) {
            (Failure::False, Some(slot), Replay::InvariantViolated { name, at, behavior }) => {
                ensure!(at == n - 1 && behavior.len() == n, "wrong failure endpoint");
                let index = p
                    .model
                    .invariants
                    .iter()
                    .position(|id| p.fns[id.index()].name == name)
                    .context("unknown failing invariant")?;
                let bounded = self.duties.get(1) == Some(&Duty::Named(Tag::Range));
                ensure!(slot == index + usize::from(bounded), "wrong failure slot");
            }
            (Failure::Deadlock, None, Replay::Matches { behavior }) if behavior.len() == n => {
                ensure!(p.model.deadlock, "deadlock check disabled");
                // V11System.Program.look counts raw steps. enabled_steps filters
                // them, so an empty list there would also accept a cut-off state.
                // Push one unconstrained observation from the matched endpoint.
                // Session has no hidden actions. Only a real emission increments
                // generated, even a self-loop merged with the implicit stutter.
                ensure!(vm.push(&event(n, Seen::Unknown)?).is_ok(), "cannot inspect deadlock");
                let probe = vm.finish();
                ensure!(
                    matches!(probe.outcome, Replay::Matches { .. }),
                    "incomplete deadlock probe"
                );
                ensure!(probe.generated == report.generated, "enabled step at claimed deadlock");

                if p.model.terminal.is_some() {
                    // Ask only about the original trace, never the probe. A
                    // missing answer or evaluation error cannot mean false.
                    use spock_engine::trace::{Holds, Options, validate_with_closure};
                    let options = Options { max_states: r.limits.max_states };
                    let end = validate_with_closure(p, &trace, &options, Some(0));
                    match end.terminal {
                        Some(Holds::None) => {}
                        Some(Holds::All) => bail!("terminal state at claimed deadlock"),
                        _ => bail!("cannot confirm nonterminal endpoint"),
                    }
                }
            }
            (_, _, Replay::Diverges { at: 0, .. }) => bail!("foreign trace start"),
            (_, _, Replay::Diverges { .. }) => bail!("foreign trace edge"),
            // Matching observations alone cannot corroborate a fault. The trace
            // API has no check for a failing successor computation or evaluator.
            (Failure::Step, None, Replay::Matches { behavior }) if behavior.len() == n => {
                bail!("step fault replay unavailable")
            }
            (Failure::Fault, Some(slot), Replay::Matches { behavior })
                if behavior.len() == n
                    && slot
                        < self.duties.len().saturating_sub(1 + usize::from(p.model.deadlock)) =>
            {
                bail!("predicate fault replay unavailable")
            }
            _ => bail!("unconfirmed trace endpoint"),
        }
        Ok(())
    }
}

impl Delivery {
    fn validate(&self, r: &Request<'_>) -> Result<Finding> {
        // Require objects even where serde also accepts positional
        // structs. The slot field must be present even for a null slot.
        ensure!(!self.body.iter().any(|b| matches!(b, b'\r' | b'\n')), "multiline reply");
        let reply: Envelope = serde_json::from_slice::<WireValue>(&self.body)
            .context("invalid reply schema")?
            .object()
            .context("invalid reply schema")?;
        ensure!(reply.schema_version == r.schema_version, "wrong reply version");
        ensure!(reply.request_id == r.request_id, "foreign request id");
        ensure!(reply.model == r.model, "wrong reply model");
        ensure!(reply.statement == STATEMENT, "wrong statement");
        let compare = |scope: &Scope, duties: &[Duty]| -> Result<()> {
            let expected = r.snapshot.selected()?;
            let received = route::Envelope {
                version: reply.schema_version,
                request_id: &reply.request_id,
                model: &reply.model,
                statement: &reply.statement,
                scope: &scope.projection(),
                duties: &duties.iter().map(route::Duty::from).collect::<Vec<_>>(),
            };
            expected.compare(&r.request_id, &received).map_err(|why| match why {
                route::Refusal::Duties => anyhow::anyhow!("duty mismatch"),
                _ => anyhow::anyhow!("route mismatch: {why:?}"),
            })
        };
        let labels = |scope: &Scope, duties: &[Duty]| -> Result<Labels> {
            compare(scope, duties)?;
            Ok(Labels {
                scope: serde_json::to_value(scope)?,
                duties: duties.iter().map(serde_json::to_value).collect::<Result<_, _>>()?,
            })
        };
        match (reply.outcome, self.status) {
            (WireOutcome::AcceptedSafe(s), 0) => {
                let ls = labels(&s.scope, &s.duties)?;
                s.validate(r)?;
                Ok(Finding::Safe(ls, s.states))
            }
            (WireOutcome::AcceptedViolation(v), 1) => {
                let ls = labels(&v.scope, &v.duties)?;
                v.validate(r)?;
                let failure = match v.failure {
                    Failure::False => "false",
                    Failure::Fault => "fault",
                    Failure::Deadlock => "deadlock",
                    Failure::Step => "step",
                };
                let trace = v
                    .trace
                    .iter()
                    .map(serde_json::value::to_raw_value)
                    .collect::<Result<_, _>>()?;
                Ok(Finding::Violation(ls, failure, v.slot, trace))
            }
            (WireOutcome::Refused(why), 15) => {
                ensure!(!why.reason.trim().is_empty(), "missing refusal reason");
                let kind = match why.kind {
                    Kind::Invalid => "invalid",
                    Kind::Unsupported => "unsupported",
                    Kind::Exhausted => "exhausted",
                };
                Ok(Finding::Refused(kind, why.reason))
            }
            _ => bail!("reply exit mismatch"),
        }
    }
}

#[cfg(test)]
mod tests;
