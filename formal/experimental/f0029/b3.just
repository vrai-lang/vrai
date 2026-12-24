# Experimental #585. Standalone Linux installation from this checkout.
b3-negative:
    python3 -IB rust_search_negative.py
    just -f ../deadlock/justfile closure-specs

# Diagnostic staging only. Each kernel probe runs in a separate process.
b3-row-stage packet sha out:
    python3 -IB ../../../ci/experimental/f0029/row_cost.py {{quote(packet)}} {{quote(sha)}} {{quote(out)}}

b3-source-check install:
    #!/usr/bin/env bash
    set -euo pipefail
    export VRAI_B3_INSTALL={{quote(install)}}
    export VRAI_B3_SEAL
    VRAI_B3_SEAL=$(cat "$VRAI_B3_INSTALL/seal")
    unset VRAI_CAPTURE
    python3 -IB rust_search_readiness.py "$VRAI_B3_INSTALL" --source
    cd ../../../spock
    CARGO_TARGET_DIR="$VRAI_B3_INSTALL/../target" cargo +1.100.1 test --locked --profile gate \
        -p spock-cli --bin spock --features experimental-rust-evidence crossed_issuers -- --ignored

b3-install out profile="legacy":
    #!/usr/bin/env bash
    set -euo pipefail
    out={{quote(out)}}
    [[ "$out" = /* && "$out" != *:* ]]
    umask 077
    mkdir "$out"
    out=$(cd "$out" && pwd -P)
    install="$out/install"
    case {{quote(profile)}} in
        legacy) python3 -IB rust_search_stage.py "$install" ;;
        experimental-b0) python3 -IB rust_search_stage.py "$install" --experimental-b0 ;;
        *) exit 2 ;;
    esac
    cd ../../../spock
    unset VRAI_CAPTURE
    export CARGO_TARGET_DIR="$out/target"
    export VRAI_B3_SEAL
    VRAI_B3_SEAL=$(cat "$install/seal")
    [[ "$VRAI_B3_SEAL" =~ ^[0-9a-f]{64}$ ]]
    cargo +1.100.1 build --locked --profile gate -p spock_types --example surface_ast_dump --features experimental-certified-run
    cp "$CARGO_TARGET_DIR/gate/examples/surface_ast_dump" "$install/"
    cargo +1.100.1 build --locked --profile gate -p spock-cli --bin spock --features experimental-rust-evidence
    cp "$CARGO_TARGET_DIR/gate/spock" "$install/"
    { rustc +1.100.1 -Vv; sha256sum Cargo.lock; cat "$install/checker/sources.sha256" "$install/seal"; } > "$install/build.txt"

b3-integration out: b3-negative (b3-install out) (b3-check out)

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
    (cd ../../../spock && CARGO_TARGET_DIR="$out/target" cargo +1.100.1 test --locked --profile gate \
        -p spock_report --lib --features experimental-evidence evidence::)
    (cd ../../../spock && CARGO_TARGET_DIR="$out/target" cargo +1.100.1 test --locked --profile gate \
        -p spock-cli --test check_one_memory --features experimental-rust-evidence)
    (cd ../../../spock && CARGO_TARGET_DIR="$out/target" cargo +1.100.1 test --locked --profile gate \
        -p spock-cli --bin spock --features experimental-rust-evidence certified_strict::search:: \
        -- --include-ignored --skip crossed_issuers --test-threads=1 --nocapture)
    python3 -IB rust_search_readiness.py "$VRAI_B3_INSTALL" "$VRAI_B3_SCRATCH"
    python3 -IB rust_search_readiness.py "$VRAI_B3_INSTALL" --reports "$out/reports"
    python3 -IB rust_search_order.py "$VRAI_B3_INSTALL"
    python3 -IB rust_search_receipts.py "$VRAI_B3_INSTALL" "$VRAI_B3_SCRATCH"

# Fresh transaction run and nonce. Bound actions must remain unsupported.
b3-tcommit-repeat out:
    #!/usr/bin/env bash
    set -euo pipefail
    out=$(cd {{quote(out)}} && pwd -P)
    unset VRAI_CAPTURE
    python3 -IB rust_search_readiness.py "$out/install" --repeat "$out/reports"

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
        (cd "$1" && CARGO_TARGET_DIR="$out/target-$2" cargo +1.100.1 build --release --locked \
            -p spock-cli --bin spock)
        cp "$out/target-$2/release/spock" "$out/$2"
    }
    build "$before/spock" base
    build "$root" head
    cd "$root"
    export CARGO_TARGET_DIR="$out/target-head"
    cargo +1.100.1 build --release --locked -p spock_types --example surface_ast_dump --features experimental-certified-run
    cp "$CARGO_TARGET_DIR/release/examples/surface_ast_dump" "$out/capture/"
    cargo +1.100.1 build --release --locked -p spock-cli --bin spock --features experimental-rust-evidence
    cp "$CARGO_TARGET_DIR/release/spock" "$out/capture/"
    { rustc +1.100.1 -Vv; sha256sum Cargo.lock; } > "$out/capture/build.txt"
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
        certified_strict::search:: -- --include-ignored --skip crossed_issuers --test-threads=1 --nocapture
    python3 -IB rust_search_order.py "$out/install" --b0 "$b0"

# #608. Isolated cold install. The B0 fixtures and the parked read-back source
# are test inputs only. No checker can opt out of the order restriction.
b3-order-accept out guards b0 readback: b3-negative (b3-order-guarded out guards b0)
    #!/usr/bin/env bash
    set -euo pipefail
    umask 077
    export LC_ALL=C
    unset VRAI_B3_SEAL VRAI_CAPTURE VRAI_B3_INSTALL VRAI_B3_SCRATCH
    out={{quote(out)}}
    guards={{quote(guards)}}
    workspace=$(cd ../../../spock && pwd -P)
    guarded() {
        python3 -B "$guards/cargo_guard.py" "$workspace" -- "$1" --locked --profile gate \
            --target-dir "$out/target" "${@:2}"
    }
    check="$out/check"
    mkdir "$check" "$out/legacy"
    python3 -IB rust_capture_cases.py "$out/install" "$out/captures"
    python3 -IB rust_search_order.py "$out/install" --b0 {{quote(b0)}} \
        --read-back {{quote(readback)}} --observations "$check/orders.json"
    guarded build -p spock_types --example ast_dump --features experimental-certified-run
    guarded build -p spock-cli --bin spock --features experimental-certified-run
    cp "$out/target/gate/spock" "$out/target/gate/examples/ast_dump" "$out/install/build.txt" "$out/legacy/"
    guarded test -p spock-cli --bin spock --features experimental-certified-run \
        certified_strict -- --test-threads=1
    python3 -IB rust_order_legacy.py "$out/legacy" "$check"
    sealed="$out/sealed"
    python3 -IB - "$sealed" "$guards/lane_lean.py" <<'PY'
    from pathlib import Path
    import runpy, sys
    runpy.run_path("rust_search_stage.py")["install"](Path(sys.argv[1]), guard=Path(sys.argv[2]))
    PY
    checker="$sealed/checker"
    export VRAI_B3_SEAL
    VRAI_B3_SEAL=$(cat "$sealed/seal")
    [[ "$VRAI_B3_SEAL" =~ ^[0-9a-f]{64}$ ]]
    guarded build -p spock-cli --bin spock --features experimental-rust-evidence
    cp "$out/target/gate/spock" "$out/install/surface_ast_dump" "$sealed/"
    cat "$out/install/build.txt" "$checker/sources.sha256" "$sealed/seal" > "$sealed/build.txt"
    python3 -IB rust_search_order.py "$sealed" --read-back {{quote(readback)}}
    python3 -IB rust_search_readiness.py "$sealed" --bound
    python3 -IB rust_search_readiness.py "$sealed" --damage
    cp RustSearchOrderControls.lean "$check/"
    cd "$check"
    run_lean() {
        python3 -B "$guards/lane_lean.py" --lean-path "$checker/modules" "$(cat "$checker/tools")" \
            -j1 -M16384 -DwarningAsError=true "$1"
    }
    run_lean RustSearchOrderControls.lean
    for model in one_proc two_procs; do
        mkdir "$model"
        (cd "$model"
         cp "$out/captures/$model/rust-run.json" "$checker/RustSearchReadiness.lean" .
         run_lean RustSearchReadiness.lean
         python3 -IB - "$checker/rust_search_check.py" <<'PY'
    from pathlib import Path
    import runpy, sys
    runpy.run_path(sys.argv[1])["imports"](Path.cwd(), "loaded.json")
    PY
         test "$(cat order)" = unsupported
         test ! -e claim.json
         cmp rust-run.json "$out/captures/$model/rust-run.json"
         echo "$model: Lean readiness withheld issuance")
    done
