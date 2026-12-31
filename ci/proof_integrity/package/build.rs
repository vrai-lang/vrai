//! #2049 Linux package. A1 and Cargo each link once. Check their recorded
//! inputs and the installed pair. Proof checks belong to the release driver.
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs, io,
    path::Path,
    process::{Command, ExitCode, Output},
};

// Both Cargo packages inherit the workspace version. Check the installed
// command's own report before handing that version to B1 and BC.
const VERSION: &str = env!("CARGO_PKG_VERSION");
const COMMAND_REV: &str = env!("VRAI_BUILD_REVISION");
const TREE: &str = env!("VRAI_BUILD_TREE");
const ENTRY: &str = "l_F0_V11_Compiled_checkBytes";
const FILTERED: &str = "l_F0_V11_Compiled_checkFilteredBytes";
const SUPPORT: &str = "
l_Surface_decodeArg l_Surface_decodeArm l_Surface_decodeBinder l_Surface_decodeBlock
l_Surface_decodeClosureParam l_Surface_decodeExpr l_Surface_decodeExprKind l_Surface_decodeParam
l_Surface_decodePattern l_Surface_decodePatternKind l_Surface_decodeStmt l_Surface_decodeTestValue
l_Surface_decodeTypeExpr l_Surface_decodeTypeExprKind l_Surface_encArg l_Surface_encArm
l_Surface_encBinder l_Surface_encBlock l_Surface_encClosureParam l_Surface_encExpr
l_Surface_encNamedParam l_Surface_encPattern l_Surface_encStmt l_Surface_encTestValue
l_Surface_encTypeExpr";
// lld records all inputs opened, even archives with no member selected.
const LEAN_LINK: &str = "
Scrt1.o clang_rt.crtbegin.o clang_rt.crtend.o crti.o crtn.o ld.so libInit.a libLake.a
libLean.a libLeanExport.a libStd.a
libc++.a libc++abi.a libc.so libc_nonshared.a libcadical.a libclang_rt.builtins.a libcrypto.a
libdl.so libgmp.a libleancpp.a libleanrt.a libm.so libpthread.so libpthread_nonshared.a librt.so
libssl.a libunwind.a libuv.a main.o";
const LEAN_RUNTIME: &str =
    "ld-linux-x86-64.so.2 libc.so.6 libdl.so.2 libm.so.6 libpthread.so.0 librt.so.1";

const RUST_RUNTIME: &str = "ld-linux-x86-64.so.2 libc.so.6 libgcc_s.so.1 libm.so.6";
// Keep repeated crate names and numbered codegen units. Only build hashes vary.
const RUST_LINK: &str = "
Scrt1.o crtbeginS.o crtendS.o crti.o crtn.o ld-linux-x86-64.so.2 libaddr2line.rlib libadler2.rlib
libahash.rlib libaho_corasick.rlib liballoc.rlib liballocator_api2.rlib libambient_authority.rlib
libannotate_snippets.rlib libanstream.rlib libanstyle.rlib libanstyle_parse.rlib
libanstyle_query.rlib libanyhow.rlib libarbitrary.rlib libarrayvec.rlib libarrayvec.rlib
libatomic_waker.rlib libaws_lc_rs.rlib libaws_lc_sys.rlib libbase64.rlib libbitflags.rlib
libbitflags.rlib libblake3.rlib libblock_buffer.rlib libblock_buffer.rlib libbumpalo.rlib
libbytes.rlib libc.so libc.so.6 libc_nonshared.a libcap_fs_ext.rlib libcap_net_ext.rlib
libcap_primitives.rlib libcap_rand.rlib libcap_std.rlib libcap_time_ext.rlib libcfg_if.rlib
libcfg_if.rlib libclap.rlib libclap_builder.rlib libclap_lex.rlib libcobs.rlib libcolorchoice.rlib
libcompiler_builtins.rlib libconsole.rlib libconst_oid.rlib libconstant_time_eq.rlib libcore.rlib
libcore_detect.rlib libcorosensei.rlib libcpufeatures.rlib libcpufeatures.rlib
libcranelift_assembler_x64.rlib libcranelift_bforest.rlib libcranelift_bforest.rlib
libcranelift_bitset.rlib libcranelift_bitset.rlib libcranelift_codegen.rlib
libcranelift_codegen.rlib libcranelift_codegen_shared.rlib libcranelift_codegen_shared.rlib
libcranelift_control.rlib libcranelift_control.rlib libcranelift_entity.rlib
libcranelift_entity.rlib libcranelift_frontend.rlib libcranelift_frontend.rlib libcranelift_jit.rlib
libcranelift_module.rlib libcranelift_native.rlib libcranelift_native.rlib libcrc32fast.rlib
libcrossbeam_channel.rlib libcrossbeam_deque.rlib libcrossbeam_epoch.rlib libcrossbeam_utils.rlib
libcrypto_common.rlib libcrypto_common.rlib libdigest.rlib libdigest.rlib libdl.a libdyn_clone.rlib
libeither.rlib libencoding_rs.rlib libequivalent.rlib libfallible_iterator.rlib
libfallible_streaming_iterator.rlib libfastrand.rlib libflate2.rlib libfluent_uri.rlib libfnv.rlib
libfoldhash.rlib libfoldhash.rlib libform_urlencoded.rlib libfs_set_times.rlib libfutures.rlib
libfutures_channel.rlib libfutures_core.rlib libfutures_executor.rlib libfutures_io.rlib
libfutures_sink.rlib libfutures_task.rlib libfutures_util.rlib libgcc.a libgcc_s.so libgcc_s.so.1
libgeneric_array.rlib libgetrandom.rlib libgetrandom.rlib libgimli.rlib libgimli.rlib libgimli.rlib
libh2.rlib libhashbrown.rlib libhashbrown.rlib libhashbrown.rlib libhashbrown.rlib libhashbrown.rlib
libhashlink.rlib libhttp.rlib libhttp_body.rlib libhttp_body_util.rlib libhttparse.rlib
libhttpdate.rlib libhumantime.rlib libhybrid_array.rlib libhyper.rlib libiana_time_zone.rlib
libidna.rlib libindexmap.rlib libindicatif.rlib libinotify.rlib libinotify_sys.rlib
libio_extras.rlib libio_lifetimes.rlib libipnet.rlib libis_terminal_polyfill.rlib libitertools.rlib
libitoa.rlib libjiff.rlib libjiff_core.rlib libjsonrpc_core.rlib libleb128.rlib liblibc.rlib
liblibc.rlib liblibm.rlib liblibsqlite3_sys.rlib liblinux_raw_sys.rlib liblinux_raw_sys.rlib
liblog.rlib liblogos.rlib liblsp_server.rlib liblsp_types.rlib libm.so libm.so.6 libmaybe_owned.rlib
libmemchr.rlib libmemchr.rlib libmemfd.rlib libmemmap2.rlib libminiz_oxide.rlib libminiz_oxide.rlib
libmio.rlib libmvec.so.1 libnotify.rlib libnotify_types.rlib libobject.rlib libobject.rlib
libonce_cell.rlib libopenssl_probe.rlib libpanic_unwind.rlib libpercent_encoding.rlib
libpin_project_lite.rlib libportable_atomic.rlib libpostcard.rlib libppv_lite86.rlib libpretty.rlib
libpsm.rlib libpthread.a librand.rlib librand_chacha.rlib librand_core.rlib librayon.rlib
librayon_core.rlib libref_cast.rlib libregalloc2.rlib libregalloc2.rlib libregex.rlib
libregex_automata.rlib libregex_syntax.rlib libregion.rlib libring.rlib librmcp.rlib librt.a
librusqlite.rlib librustc_demangle.rlib librustc_hash.rlib librustc_std_workspace_alloc.rlib
librustc_std_workspace_core.rlib librustix.rlib librustix.rlib librustix_linux_procfs.rlib
librustls.rlib librustls.rlib librustls_native_certs.rlib librustls_pki_types.rlib
librustls_platform_verifier.rlib libsame_file.rlib libschemars.rlib libscopeguard.rlib
libsemver.rlib libserde.rlib libserde_core.rlib libserde_json.rlib libserde_spanned.rlib
libsha2.rlib libsha2.rlib libsimd_adler32.rlib libsimdutf8.rlib libslab.rlib libsmallvec.rlib
libsocket2.rlib libspock_cache.rlib libspock_check.rlib libspock_cli.rlib libspock_engine.rlib
libspock_gpu.rlib libspock_ir.rlib libspock_lint.rlib libspock_lsp.rlib libspock_migrate.rlib
libspock_report.rlib libspock_smt.rlib libspock_syntax.rlib libspock_trace.rlib libspock_types.rlib
libsptr.rlib libstacker.rlib libstd.rlib libstd_detect.rlib libstreaming_iterator.rlib
libstrsim.rlib libsubtle.rlib libsystem_interface.rlib libtarget_lexicon.rlib libtempfile.rlib
libtermcolor.rlib libthiserror.rlib libthiserror.rlib libtinyvec.rlib libtokio.rlib
libtokio_rustls.rlib libtokio_util.rlib libtoml.rlib libtoml_datetime.rlib libtoml_parser.rlib
libtracing.rlib libtracing_core.rlib libtree_sitter.rlib libtree_sitter_language.rlib
libtree_sitter_tlaplus.rlib libtry_lock.rlib libtyped_arena.rlib libtypenum.rlib
libunicode_bidi.rlib libunicode_general_category.rlib libunicode_normalization.rlib
libunicode_width.rlib libunit_prefix.rlib libuntrusted.rlib libunwind.rlib libureq.rlib
libureq_proto.rlib liburl.rlib libutf8_zero.rlib libutf8parse.rlib libutil.a libuuid.rlib
libwalkdir.rlib libwant.rlib libwasm_encoder.rlib libwasmparser.rlib libwasmprinter.rlib
libwasmtime.rlib libwasmtime_asm_macros.rlib libwasmtime_component_util.rlib
libwasmtime_cranelift.rlib libwasmtime_environ.rlib libwasmtime_fiber.rlib
libwasmtime_internal_core.rlib libwasmtime_internal_jit_icache_coherence.rlib
libwasmtime_jit_icache_coherence.rlib libwasmtime_math.rlib libwasmtime_slab.rlib
libwasmtime_wasi.rlib libwasmtime_wasi_http.rlib libwebpki.rlib libwebpki.rlib libwebpki_roots.rlib
libwebpki_roots.rlib libwiggle.rlib libwinnow.rlib libwinnow.rlib libzerocopy.rlib libzeroize.rlib
libzmij.rlib spock.rcgu.o spock.spock-cgu.00.rcgu.o spock.spock-cgu.01.rcgu.o
spock.spock-cgu.02.rcgu.o spock.spock-cgu.03.rcgu.o spock.spock-cgu.04.rcgu.o
spock.spock-cgu.05.rcgu.o spock.spock-cgu.06.rcgu.o spock.spock-cgu.07.rcgu.o
spock.spock-cgu.08.rcgu.o spock.spock-cgu.09.rcgu.o spock.spock-cgu.10.rcgu.o
spock.spock-cgu.11.rcgu.o spock.spock-cgu.12.rcgu.o spock.spock-cgu.13.rcgu.o
spock.spock-cgu.14.rcgu.o spock.spock-cgu.15.rcgu.o symbols.o";

#[derive(Debug, PartialEq, Eq)]
enum Failure {
    Incomplete(String),
    Rejected(String),
}
type Result<T> = std::result::Result<T, Failure>;

fn incomplete(e: impl std::fmt::Display) -> Failure {
    Failure::Incomplete(e.to_string())
}
fn rejected(e: impl std::fmt::Display) -> Failure {
    Failure::Rejected(e.to_string())
}
impl From<io::Error> for Failure {
    fn from(e: io::Error) -> Self {
        incomplete(e)
    }
}
impl From<serde_json::Error> for Failure {
    fn from(e: serde_json::Error) -> Self {
        incomplete(e)
    }
}

type Files = BTreeMap<String, String>;
fn digest(path: impl AsRef<Path>) -> Result<String> {
    let mut h = Sha256::new();
    io::copy(&mut fs::File::open(path)?, &mut h)?;
    Ok(format!("{:x}", h.finalize()))
}

fn same_list(
    label: &str,
    expected: &str,
    actual: impl IntoIterator<Item = impl AsRef<str>>,
) -> Result<()> {
    let mut want = expected.split_whitespace().collect::<Vec<_>>();
    let mut got = actual
        .into_iter()
        .map(|s| s.as_ref().to_owned())
        .collect::<Vec<_>>();
    want.sort_unstable();
    got.sort_unstable();
    if got != want {
        let extra = got.iter().find(|s| !want.contains(&s.as_str()));
        let missing = want.iter().find(|s| !got.iter().any(|g| g == **s));
        return Err(rejected(format!(
            "{label} input list differs, extra {extra:?}, missing {missing:?}"
        )));
    }
    Ok(())
}

#[derive(Serialize, Deserialize)]
struct Program {
    sha256: String,
    inputs: Files,
    runtime: Files,
}

#[derive(Serialize, Deserialize)]
struct Manifest {
    version: String,
    revision: String,
    tree: String,
    tools: String,
    sources: String,
    entry: String,
    filtered_entry: String,
    support: Vec<String>,
    a1: Files,
    checker: Program,
    command: Program,
    embedded_sha256: String,
}

// Compare stable Rust names, retaining full filenames and digests in the manifest.
fn link_name(file: &str) -> String {
    let hex = |h: &str| h.len() == 16 && h.bytes().all(|b| b.is_ascii_hexdigit());
    if let Some((name, h)) = file.strip_suffix(".rlib").and_then(|s| s.rsplit_once('-'))
        && hex(h)
    {
        return format!("{name}.rlib");
    }
    if let Some(stem) = file.strip_suffix(".rcgu.o") {
        if let Some((unit, n)) = stem.rsplit_once("-cgu.")
            && let Some((name, h)) = unit.rsplit_once('.')
            && hex(h)
        {
            return format!("{name}-cgu.{n}.rcgu.o");
        }
        if let Some((name, h)) = stem.rsplit_once('.')
            && (20..=25).contains(&h.len())
            && h.bytes()
                .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit())
        {
            return format!("{name}.rcgu.o");
        }
    }
    file.to_owned()
}

// Both lld invocations save their inputs during the actual link. This also
// catches stale objects no longer present after rustc cleans up its temps.
fn link_inputs(dir: &str, expected: &str) -> Result<Files> {
    let mut todo = vec![Path::new(dir).to_owned()];
    let mut files = Files::new();
    while let Some(path) = todo.pop() {
        for item in fs::read_dir(path)? {
            let item = item?;
            if item.file_type()?.is_dir() {
                todo.push(item.path());
                continue;
            }
            let name = item
                .file_name()
                .into_string()
                .map_err(|_| incomplete("invalid input name"))?;
            if files.insert(name, digest(item.path())?).is_some() {
                return Err(rejected("duplicate linker input"));
            }
        }
    }
    same_list(
        dir,
        expected,
        files
            .keys()
            .filter(|s| !matches!(s.as_str(), "response.txt" | "version.txt"))
            .map(|s| link_name(s)),
    )?;
    println!(
        "{dir} matched {} committed inputs",
        expected.split_whitespace().count()
    );
    Ok(files)
}

const LOADER: &str = "/lib64/ld-linux-x86-64.so.2";
fn runtime(binary: &Path, loader: &str) -> Result<Files> {
    let out = Command::new(loader)
        .env_clear()
        .arg("--list")
        .arg(binary)
        .output()?;
    if !out.status.success() {
        return Err(incomplete("loader failed"));
    }
    let mut files = Files::from([(loader.into(), digest(loader)?)]);
    for row in std::str::from_utf8(&out.stdout)
        .map_err(incomplete)?
        .lines()
        .map(str::trim)
    {
        if row.starts_with("linux-vdso.") || row.starts_with(loader) {
            continue;
        }
        let path = row
            .split_once(" => ")
            .and_then(|(_, s)| s.split_whitespace().next())
            .ok_or_else(|| incomplete("unrecognized loader output"))?;
        files.insert(path.into(), digest(path)?);
    }
    Ok(files)
}

fn program(file: &str, dir: &str, linked: &str, loaded: &str) -> Result<Program> {
    let inputs = link_inputs(dir, linked)?;
    let runtime = runtime(Path::new(file), LOADER)?;
    same_list(
        file,
        loaded,
        runtime.keys().filter_map(|p| p.rsplit('/').next()),
    )?;
    Ok(Program {
        sha256: digest(file)?,
        inputs,
        runtime,
    })
}

fn checked_support(map: &str) -> Result<Vec<String>> {
    for (symbol, name) in [(ENTRY, "checkBytes"), (FILTERED, "checkFilteredBytes")] {
        let entry = format!("{symbol}\tlocal\t[\"F0\",\"V11\",\"Compiled\",\"{name}\"]");
        let mut rows = map.lines().filter(|s| s.split('\t').next() == Some(symbol));
        let Some(row) = rows.next() else {
            return Err(incomplete(format!(
                "awaiting A1 with both entries and its support list, missing {symbol}"
            )));
        };
        if row != entry || rows.next().is_some() {
            return Err(rejected(format!("wrong checker entry {symbol}")));
        }
    }
    let mut support = Vec::new();
    for row in map.lines() {
        if let [name, "support", _] = row.split('\t').collect::<Vec<_>>()[..] {
            support.push(name.to_owned())
        }
    }
    same_list("support", SUPPORT, &support)?;
    Ok(support)
}

fn release(pin: &str) -> Result<()> {
    let mut a1 = Files::new();
    for file in ["main.c", "main.symbols.tsv", "main.o", "vrai-checker"] {
        a1.insert(file.to_owned(), digest(Path::new("emit").join(file))?);
    }
    let support = checked_support(&fs::read_to_string("emit/main.symbols.tsv")?)?;
    let checker = program("emit/vrai-checker", "lean-link", LEAN_LINK, LEAN_RUNTIME)?;
    if checker.inputs.get("main.o") != a1.get("main.o") {
        return Err(rejected("old main.o"));
    }
    if checker.sha256 != pin {
        return Err(rejected("wrong checker pin"));
    }
    let command = program("target/debug/spock", "rust-link", RUST_LINK, RUST_RUNTIME)?;
    let manifest = Manifest {
        version: VERSION.into(),
        revision: COMMAND_REV.into(),
        tree: TREE.into(),
        tools: fs::read_to_string("tools")?,
        sources: fs::read_to_string("sources")?,
        entry: ENTRY.into(),
        filtered_entry: FILTERED.into(),
        support,
        a1,
        checker,
        command,
        embedded_sha256: pin.into(),
    };
    let bytes = serde_json::to_vec(&manifest)?;
    fs::write("manifest.json", &bytes)?;
    let hash = format!("{:x}", Sha256::digest(&bytes));
    inspect(Path::new("package"), Path::new("manifest.json"), &hash)?;
    fs::write("spock.sha256", format!("{}\n", manifest.command.sha256))?;
    fs::write(
        "vrai-checker.sha256",
        format!("{}\n", manifest.checker.sha256),
    )?;
    fs::write("version", format!("{VERSION}\n"))?;
    println!("A5 installed {VERSION} {COMMAND_REV} manifest {hash}");
    Ok(())
}

fn check_revision(rev: &str) -> Result<()> {
    if rev != COMMAND_REV {
        return Err(rejected("wrong command revision"));
    }
    Ok(())
}

fn valid_pin(pin: &str) -> bool {
    pin.len() == 64 && pin.bytes().all(|b| matches!(b,b'0'..=b'9'|b'a'..=b'f'))
}

// Verify the installed files against the manifest from the build step.
fn inspect(dir: &Path, external: &Path, pin: &str) -> Result<()> {
    let manifest = external
        .canonicalize()
        .map_err(|_| incomplete("external manifest unavailable"))?;
    if manifest.starts_with(dir.canonicalize()?) {
        return Err(rejected("package-supplied manifest"));
    }
    let data = fs::read(manifest)?;
    if format!("{:x}", Sha256::digest(&data)) != pin {
        return Err(rejected("manifest digest mismatch"));
    }
    let m: Manifest =
        serde_json::from_slice(&data).map_err(|_| incomplete("malformed external manifest"))?;
    check_revision(&m.revision)?;
    if m.version != VERSION || m.tree != TREE || m.entry != ENTRY || m.filtered_entry != FILTERED {
        return Err(rejected("wrong package version"));
    }
    if m.embedded_sha256 != m.checker.sha256 {
        return Err(rejected("wrong checker pin"));
    }
    for (name, p) in [("vrai-checker", m.checker), ("spock", m.command)] {
        let path = dir.join(name);
        if digest(&path)? != p.sha256 {
            return Err(rejected(format!("{name} exchanged")));
        }
        if runtime(&path, LOADER)? != p.runtime {
            return Err(rejected("changed runtime library"));
        }
    }
    println!("both installed programs and runtime libraries matched");
    smoke(dir, &m.embedded_sha256)
}

// Check the actual B2/C1 path, including the pin it reports after launching
// its sibling. Exercise both paths, including the filtered entry.
fn smoke(dir: &Path, pin: &str) -> Result<()> {
    let files = fs::read_dir(dir)?
        .map(|f| f.map(|e| e.file_name()))
        .collect::<io::Result<BTreeSet<_>>>()?;
    if files != BTreeSet::from(["spock", "vrai-checker"].map(std::ffi::OsString::from)) {
        return Err(rejected("unexpected sibling"));
    }
    let invoke = |file: &str, model: &str| {
        Command::new(dir.join("spock"))
            .env_clear()
            .arg("experimental-compiled")
            .arg(fs::canonicalize(file)?)
            .args(["--model", model, "--json"])
            .output()
    };
    for (file, model, verdict, exit) in [
        ("sets.spock", "empty_set_ok", "safe", 0),
        ("sets.spock", "empty_set_bad", "violation", 1),
        ("cuts.spock", "state_cut_ok", "safe", 0),
    ] {
        let run = invoke(file, model)?;
        check_reply(&run, model, verdict, exit, pin)?;
    }
    Ok(())
}

fn check_reply(run: &Output, model: &str, verdict: &str, exit: i32, pin: &str) -> Result<()> {
    if run.status.code() != Some(exit) || !run.stderr.is_empty() {
        return Err(rejected(format!(
            "{model}: {} {}",
            run.status,
            String::from_utf8_lossy(&run.stderr)
        )));
    }
    let report: serde_json::Value =
        serde_json::from_slice(&run.stdout).map_err(|_| rejected("invalid command JSON"))?;
    let c = &report["coverage"];
    let r = &report["reply"];
    let answer = &r["outcome"][format!("accepted_{verdict}")];
    let (scope, states, schema) = if model == "state_cut_ok" {
        (
            serde_json::json!({"kind":"full_constrained","filters":[{"key":"constraints","position":3,"method":"at_start"}]}),
            1,
            2,
        )
    } else {
        (serde_json::json!("full"), 2, 1)
    };
    if c["model"] != model
        || c["verdict"] != verdict
        || c["exit"] != exit
        || c["experimental"] != true
        || c["unsigned"] != true
        || c["schema_version"] != 1
        || c["duties"] != serde_json::json!(["step", ["invariant", 0], "deadlock"])
        || c["scope"] != scope
        || r["schema_version"] != schema
        || c["build"]["checker_sha256"] != pin
        || c["build"]["revision"] != COMMAND_REV
        || c["build"]["version"] != VERSION
        || !c["request_id"].as_str().is_some_and(valid_pin)
        || c["request_id"] != r["request_id"]
        || r["model"] != model
        || answer["scope"] != c["scope"]
        || answer["duties"] != c["duties"]
        || (exit == 0 && answer["states"] != states)
        || (exit == 1
            && (answer["slot"] != 0
                || answer["failure"] != "false"
                || answer["trace"] != serde_json::json!([{"a":[0],"k":0},{"a":[2],"k":0}])))
    {
        return Err(rejected("command fixture reply mismatch"));
    }
    println!("PASS package {model} {verdict} exit={exit} checker={pin} reply={r}");
    Ok(())
}

fn finish(result: Result<()>) -> ExitCode {
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(Failure::Rejected(e)) => {
            eprintln!("REJECTED: {e}");
            ExitCode::FAILURE
        }
        Err(Failure::Incomplete(e)) => {
            eprintln!("INCOMPLETE: {e}");
            ExitCode::from(2)
        }
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    finish(match args.as_slice() {
        [mode, pin] if mode == "release" && valid_pin(pin) => release(pin),
        [mode, dir, manifest, pin] if mode == "install" && valid_pin(pin) => {
            inspect(Path::new(dir), Path::new(manifest), pin)
        }
        [mode, ..] if mode == "install" && args.len() <= 4 => {
            Err(incomplete("missing or malformed external manifest digest"))
        }
        _ => Err(incomplete(
            "expected release PIN or install DIR MANIFEST PIN",
        )),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    fn incomplete_exit<T>(result: Result<T>) {
        assert!(matches!(result, Err(Failure::Incomplete(_))));
        assert_eq!(finish(result.map(|_| ())), ExitCode::from(2));
    }
    #[test]
    fn plain_only_is_incomplete_and_wrong_filtered_entry_rejects() {
        let plain =
            "l_F0_V11_Compiled_checkBytes\tlocal\t[\"F0\",\"V11\",\"Compiled\",\"checkBytes\"]";
        incomplete_exit(checked_support(plain));
        let filtered = "l_F0_V11_Compiled_checkFilteredBytes\tlocal\t[\"F0\",\"V11\",\"Compiled\",\"checkFilteredBytes\"]";
        let mut map = format!("{plain}\n{filtered}\n");
        for name in SUPPORT.split_whitespace() {
            map.push_str(&format!("{name}\tsupport\t[]\n"));
        }
        assert_eq!(checked_support(&map).unwrap().len(), 25);
        let wrong = map.replace("\"checkFilteredBytes\"", "\"checkBytes\"");
        assert!(
            matches!(checked_support(&wrong),Err(Failure::Rejected(e)) if e.contains(FILTERED))
        );
    }
    #[test]
    fn wrong_exit_diagnostics_and_invalid_replies_reject() {
        let check = |run: &Output, why: &str| {
            let result = check_reply(run, "empty_set_bad", "violation", 1, "");
            assert!(matches!(&result,Err(Failure::Rejected(e)) if e.contains(why)));
            assert_eq!(finish(result), ExitCode::FAILURE);
        };
        check(
            &Command::new("/bin/true").output().unwrap(),
            "empty_set_bad",
        );
        let mut run = Command::new("/bin/false").output().unwrap();
        check(&run, "invalid command JSON");
        run.stdout = b"{}".to_vec();
        check(&run, "reply mismatch");
        run.stderr = b"diagnostic".to_vec();
        check(&run, "diagnostic");
    }
    #[test]
    fn rust_names_preserve_crates_and_unit_numbers() {
        for n in 19..=26 {
            let name = format!("spock.{}.rcgu.o", "x".repeat(n));
            let expected = if (20..=25).contains(&n) {
                "spock.rcgu.o"
            } else {
                &name
            };
            assert_eq!(link_name(&name), expected);
        }
        let dir = tempfile::tempdir().unwrap();
        for f in [
            "liba-1234567890abcdef.rlib",
            "liba-abcdef0123456789.rlib",
            "spock.spock.0123456789abcdef-cgu.02.rcgu.o",
            "spock.3d6ml1muhhnrknt3dj1l3gq19.rcgu.o",
        ] {
            fs::write(dir.path().join(f), b"object").unwrap();
        }
        let path = dir.path().to_str().unwrap();
        let files = link_inputs(
            path,
            "liba.rlib liba.rlib spock.spock-cgu.02.rcgu.o spock.rcgu.o",
        )
        .unwrap();
        assert!(files.contains_key("liba-1234567890abcdef.rlib"));
        for wrong in [
            "liba.rlib spock.spock-cgu.02.rcgu.o spock.rcgu.o",
            "liba.rlib libb.rlib spock.spock-cgu.02.rcgu.o spock.rcgu.o",
            "liba.rlib liba.rlib spock.spock-cgu.01.rcgu.o spock.rcgu.o",
        ] {
            assert!(matches!(
                link_inputs(path, wrong),
                Err(Failure::Rejected(_))
            ));
        }
    }
    #[test]
    fn previous_command_is_rejected() {
        assert_eq!(
            check_revision("4fb8aa2986a52ccca58f570b5aa46e82566d79f4"),
            Err(rejected("wrong command revision"))
        );
    }
    #[test]
    fn stale_inputs_are_rejected() {
        for extra in ["project.o", "old.a"] {
            let mut rows: Vec<_> = LEAN_LINK.split_whitespace().collect();
            rows.push(extra);
            assert!(
                matches!(same_list("checker",LEAN_LINK,rows),Err(Failure::Rejected(why)) if why.contains(extra))
            );
        }
    }
    #[test]
    fn missing_loader_is_incomplete() {
        let scratch = tempfile::tempdir().unwrap();
        let absent = scratch.path().join("absent");
        incomplete_exit(runtime(Path::new("/bin/true"), absent.to_str().unwrap()));
    }
    #[test]
    fn failed_tool_is_incomplete() {
        incomplete_exit(runtime(Path::new("/bin/true"), "/bin/false"));
    }
}
