//! Records the commit `spock` was built from, for `spock --version` (F0010 provenance): the
//! short hash, with `-dirty` when tracked files had uncommitted changes, or `unknown` outside a
//! git checkout (a published crate). Both are read when this script runs: after a change under
//! `crates`, to `Cargo.toml` or `Cargo.lock`, or to git's HEAD, index or current branch.

use std::{env, path::Path, process::Command};

fn git(args: &[&str]) -> Option<String> {
    let out = Command::new("git").args(args).output().ok()?;
    out.status.success().then(|| String::from_utf8_lossy(&out.stdout).trim().to_owned())
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    // A packaged CLI is its own workspace. Ask the Cargo running this build
    // which lockfile to embed, even when both checkouts have a Cargo.lock.
    let workspace = Command::new(env::var_os("CARGO").ok_or("missing Cargo executable")?)
        .args(["locate-project", "--workspace", "--message-format", "plain"])
        .output()?;
    if !workspace.status.success() {
        return Err(String::from_utf8(workspace.stderr)?.into());
    }
    let manifest = String::from_utf8(workspace.stdout)?;
    let lock = Path::new(manifest.trim_end()).with_file_name("Cargo.lock");
    println!("cargo:rerun-if-changed={}", lock.display());
    println!("cargo:rustc-env=SPOCK_LOCKFILE={}", lock.display());

    println!("cargo:rerun-if-changed=SKILL.md");
    // Cargo reruns this script, and rebuilds the crate, on every build while a watched path is
    // missing. `.git` is not necessarily under `root` (here it is one level up, and a file in a
    // linked worktree), so ask git where its files are and watch only the ones that exist.
    // `logs/HEAD` grows with every commit, reset and checkout.
    let root = concat!(env!("CARGO_MANIFEST_DIR"), "/../..");
    let branch = git(&["-C", root, "symbolic-ref", "-q", "HEAD"]);
    let git_files = ["HEAD", "index", "logs/HEAD", "packed-refs"]
        .into_iter()
        .chain(branch.as_deref())
        .filter_map(|name| git(&["-C", root, "rev-parse", "--git-path", name]));
    for watched in ["crates".to_owned(), "Cargo.toml".to_owned()].into_iter().chain(git_files) {
        // `join` keeps the absolute paths git returns as they are.
        let path = Path::new(root).join(watched);
        if path.exists() {
            println!("cargo:rerun-if-changed={}", path.display());
        }
    }
    let commit = match git(&["-C", root, "rev-parse", "--short", "HEAD"]) {
        Some(hash) => {
            let dirty = git(&[
                "--no-optional-locks",
                "-C",
                root,
                "status",
                "--porcelain",
                "--untracked-files=no",
            ])
            .is_some_and(|s| !s.is_empty());
            if dirty { format!("{hash}-dirty") } else { hash }
        }
        None => "unknown".to_owned(),
    };
    println!("cargo:rustc-env=SPOCK_COMMIT={commit}");
    Ok(())
}
