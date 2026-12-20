# Experimental #585. Standalone Linux installation from this checkout.
b3-negative:
    python3 -IB rust_search_negative.py

b3-install out:
    #!/usr/bin/env bash
    set -euo pipefail
    out={{quote(out)}}
    [[ "$out" = /* && "$out" != *:* ]]
    umask 077
    mkdir "$out"
    out=$(cd "$out" && pwd -P)
    install="$out/install"
    python3 -IB rust_search_stage.py "$install"
    cd ../../../spock
    unset VRAI_CAPTURE
    export CARGO_TARGET_DIR="$out/target"
    export VRAI_B3_SEAL
    VRAI_B3_SEAL=$(cat "$install/seal")
    [[ "$VRAI_B3_SEAL" =~ ^[0-9a-f]{64}$ ]]
    cargo +1.97 build --locked --profile gate -p spock_types --example surface_ast_dump --features experimental-certified-run
    cp "$CARGO_TARGET_DIR/gate/examples/surface_ast_dump" "$install/"
    cargo +1.97 build --locked --profile gate -p spock-cli --bin spock --features experimental-rust-evidence
    cp "$CARGO_TARGET_DIR/gate/spock" "$install/"
    { rustc +1.97 -Vv; sha256sum Cargo.lock; cat "$install/checker/sources.sha256" "$install/seal"; } > "$install/build.txt"

# The engine tests save their actual observed packets for independent checking.
b3-integration out: b3-negative (b3-install out)
    #!/usr/bin/env bash
    set -euo pipefail
    out=$(cd {{quote(out)}} && pwd -P)
    export VRAI_B3_INSTALL="$out/install" VRAI_B3_SCRATCH="$out/captures"
    export VRAI_B3_SEAL
    VRAI_B3_SEAL=$(cat "$VRAI_B3_INSTALL/seal")
    unset VRAI_CAPTURE
    mkdir -m 700 "$VRAI_B3_SCRATCH"
    (cd ../../../spock && CARGO_TARGET_DIR="$out/target" cargo +1.97 test --locked --profile gate \
        -p spock-cli --bin spock --features experimental-rust-evidence certified_strict::search:: \
        -- --include-ignored --test-threads=1 --nocapture)
    python3 -IB rust_search_readiness.py "$VRAI_B3_INSTALL" "$VRAI_B3_SCRATCH"
    python3 -IB rust_search_readiness.py "$VRAI_B3_INSTALL"
    python3 -IB rust_search_receipts.py "$VRAI_B3_INSTALL" "$VRAI_B3_SCRATCH"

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

# #608. Compare ordinary and strict outcomes, including independently supplied B0 inputs.
b3-order install:
    python3 -IB rust_search_order.py {{quote(install)}}

# Local delivery lane. The guard owns each individual build and test.
b3-order-guarded out guards b0:
    #!/usr/bin/env bash
    set -euo pipefail
    out={{quote(out)}}
    guards={{quote(guards)}}
    b0={{quote(b0)}}
    export LC_ALL=C
    unset VRAI_B3_SEAL VRAI_CAPTURE
    export VRAI_B3_INSTALL="$out/install" VRAI_B3_SCRATCH="$out/captures"
    mkdir -m 700 "$out" "$out/install" "$out/captures"
    workspace=$(cd ../../../spock && pwd -P)
    guarded() {
        python3 -B "$guards/cargo_guard.py" "$workspace" -- "$1" --locked --profile gate \
            --target-dir "$out/target" "${@:2}"
    }
    guarded build -p spock_types --example surface_ast_dump --features experimental-certified-run
    cp "$out/target/gate/examples/surface_ast_dump" "$out/install/"
    guarded build -p spock-cli --bin spock --features experimental-rust-evidence
    cp "$out/target/gate/spock" "$out/install/"
    git rev-parse HEAD > "$out/install/build.txt"
    guarded test -p spock-cli --bin spock --features experimental-rust-evidence \
        certified_strict::search:: -- --include-ignored --test-threads=1 --nocapture
    python3 -IB rust_search_order.py "$out/install" "$b0/b0_safe.spock" "$b0/b0_bad.spock"
