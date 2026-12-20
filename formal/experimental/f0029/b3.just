# Experimental #585. Standalone Linux installation from this checkout.
b3-negative:
    python3 -IB rust_search_negative.py

# Diagnostic staging only. Each kernel probe runs in a separate process.
b3-row-stage packet sha out:
    python3 -IB ../../../ci/experimental/f0029/row_cost.py {{quote(packet)}} {{quote(sha)}} {{quote(out)}}

# bundle builds the selected production proof inside the installation seal.
b3-install out mode="plain":
    #!/usr/bin/env bash
    set -euo pipefail
    out={{quote(out)}}
    mode={{quote(mode)}}
    [[ "$out" = /* && "$out" != *:* ]]
    [[ "$mode" = plain || "$mode" = bundle ]]
    umask 077
    mkdir "$out"
    out=$(cd "$out" && pwd -P)
    install="$out/install"
    unset VRAI_CAPTURE VRAI_B3_SEAL
    export CARGO_TARGET_DIR="$out/target"
    (cd ../../../spock && cargo +1.97 build --locked --profile gate -p spock_types --example surface_ast_dump --features experimental-certified-run)
    exporter="$CARGO_TARGET_DIR/gate/examples/surface_ast_dump"
    if [[ "$mode" == bundle ]]; then
        python3 -IB rust_search_stage.py "$install" "$exporter"
    else
        python3 -IB rust_search_stage.py "$install"
        cp "$exporter" "$install/"
    fi
    cd ../../../spock
    export VRAI_B3_SEAL
    VRAI_B3_SEAL=$(cat "$install/seal")
    [[ "$VRAI_B3_SEAL" =~ ^[0-9a-f]{64}$ ]]
    cargo +1.97 build --locked --profile gate -p spock-cli --bin spock --features experimental-rust-evidence
    cp "$CARGO_TARGET_DIR/gate/spock" "$install/"
    { rustc +1.97 -Vv; sha256sum Cargo.lock; cat "$install/checker/sources.sha256" "$install/seal"; } > "$install/build.txt"

b3-integration out: b3-negative (b3-install out) (b3-check out)

# Check the sealed installation without issuing a receipt.
b3-bundle-check out:
    python3 -IB rust_search_readiness.py {{quote(out)}}/install --bundle

# The engine tests save their actual observed packets for independent checking.
b3-check out:
    #!/usr/bin/env bash
    set -euo pipefail
    out=$(cd {{quote(out)}} && pwd -P)
    export VRAI_B3_INSTALL="$out/install" VRAI_B3_SCRATCH="$out/captures"
    export VRAI_B3_SEAL
    VRAI_B3_SEAL=$(cat "$VRAI_B3_INSTALL/seal")
    unset VRAI_CAPTURE
    mkdir -m 700 "$VRAI_B3_SCRATCH" "$out/reports"
    python3 -IB rust_search_readiness.py "$VRAI_B3_INSTALL" --reports "$out/reports"
    export VRAI_B3_PRIOR="$out/reports/three_rms.json"
    (cd ../../../spock && CARGO_TARGET_DIR="$out/target" cargo +1.97 test --locked --profile gate \
        -p spock-cli --bin spock --features experimental-rust-evidence certified_strict::search:: \
        -- --include-ignored --test-threads=1 --nocapture)
    python3 -IB rust_search_readiness.py "$VRAI_B3_INSTALL" "$VRAI_B3_SCRATCH"
    python3 -IB rust_search_receipts.py "$VRAI_B3_INSTALL" "$VRAI_B3_SCRATCH"

# A new verifier process and nonce on the same installation.
b3-tcommit-repeat out:
    #!/usr/bin/env bash
    set -euo pipefail
    out=$(cd {{quote(out)}} && pwd -P)
    unset VRAI_CAPTURE
    python3 -IB rust_search_readiness.py "$out/install" --repeat "$out/reports"

# A supported graph with new spans must rebuild the complete production proof.
b3-bundle-fallback out:
    #!/usr/bin/env bash
    set -euo pipefail
    out=$(cd {{quote(out)}} && pwd -P)
    unset VRAI_CAPTURE
    python3 -IB rust_search_readiness.py "$out/install" --shifted "$out/reports"

# Two fresh builds and four isolated strict transactions, run serially.
b3-reuse-pair out:
    python3 -IB rust_family_pair.py {{quote(out)}}

# Recompute the measurements without another build or search.
b3-reuse-report out:
    python3 -IB rust_family_pair.py {{quote(out)}} --report

# Run the same harness for both releases. The reference is a separate checkout.
b3-perf before out:
    #!/usr/bin/env bash
    set -euo pipefail
    before={{quote(before)}}
    out={{quote(out)}}
    [[ "$before" = /* && "$out" = /* ]]
    unset VRAI_B3_SEAL VRAI_CAPTURE
    mkdir -m 700 "$out"
    mkdir "$out/capture"
    root=$(cd ../../../spock && pwd -P)
    for file in specs/lost_update.spock specs/kvstore.spock; do cmp "$before/spock/$file" "$root/$file"; done
    build() {
        (cd "$1" && CARGO_TARGET_DIR="$out/target-$2" cargo +1.97 build --release --locked \
            -p spock-cli --bin spock)
        cp "$out/target-$2/release/spock" "$out/$2"
    }
    build "$before/spock" base
    build "$root" head
    cd "$root"
    export CARGO_TARGET_DIR="$out/target-head"
    cargo +1.97 build --release --locked -p spock_types --example surface_ast_dump --features experimental-certified-run
    cp "$CARGO_TARGET_DIR/release/examples/surface_ast_dump" "$out/capture/"
    cargo +1.97 build --release --locked -p spock-cli --bin spock --features experimental-rust-evidence
    cp "$CARGO_TARGET_DIR/release/spock" "$out/capture/"
    { rustc +1.97 -Vv; sha256sum Cargo.lock; } > "$out/capture/build.txt"
    git -C "$before" rev-parse HEAD
    git rev-parse HEAD
    sha256sum "$out/base" "$out/head" "$out/capture/spock"
    cd - >/dev/null
    python3 -IB rust_search_perf.py "$out"
