#!/usr/bin/env bash
# The one place a workflow installs elan: a pinned installer script, checked before it runs.
# GitHub can answer 503 for a minute or two. curl doubles its pause from one second, so seven
# retries wait 127 seconds.
set -euo pipefail
bootstrap=$(mktemp)
trap 'rm -f "$bootstrap"' EXIT
curl -fsSL --retry 7 --retry-all-errors https://raw.githubusercontent.com/leanprover/elan/36ddaff586712bd1b667caf5ee2a55137eb5a89a/elan-init.sh -o "$bootstrap"
echo "a620ff1641616222c8d37c54845492004bb84d6877cdbc944dd65c1aa685bf53  $bootstrap" | shasum -a 256 -c -
sh "$bootstrap" -y --default-toolchain none
echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
