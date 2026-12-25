# Private #602 / #522 CP3. All recipes stop before search or issuance.
set shell := ["bash", "-euo", "pipefail", "-c"]
export PATH := "/Users/vera/.local/share/mise/installs/python/3.14.7/bin:/Users/vera/.elan/bin:/Users/vera/.cargo/bin:/opt/homebrew/bin:/usr/bin:/bin:/usr/sbin:/sbin"

# Build-free checks. Supply the exact detached candidate and read-only OPS-96.
[positional-arguments]
preflight head guards frozen:
    python3 -IB b1_release.py preflight "$@"
    python3 -IB test_b1_release.py -v
    python3 -IBS test_guard_source.py -v
    python3 -IBS test_cold_guards.py -v
    python3 -IBS ../../../spock/crates/spock/src/certified_strict/search/checker/test_phase.py -v
    python3 -B ../b1provider/test_build.py -v
    just -f b3.just b3-negative
    just -f ../../../ci/experimental/driver-compat/justfile host-controls scalar-controls

# Serial Ops only. An interrupted output directory cannot be resumed.
[positional-arguments]
build head guards frozen out:
    umask 077 && python3 -IB b1_release.py build "$@"

# Supply the build.json SHA-256 retained outside the installation.
[positional-arguments]
verify head guards frozen out evidence:
    python3 -IB b1_release.py verify "$@"
