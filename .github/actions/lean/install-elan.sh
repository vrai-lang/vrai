#!/usr/bin/env bash
# The one place a workflow installs elan: the installer script kept beside this one, checked
# before it runs. It is leanprover/elan's at 36ddaff586712bd1b667caf5ee2a55137eb5a89a
# (licence: elan-init.LICENSE), copied so that no outage of raw.githubusercontent.com stops a job.
# The script downloads the elan binary of the latest release from github.com, and elan downloads
# the toolchain from releases.lean-lang.org.
set -euo pipefail
script="$(dirname "${BASH_SOURCE[0]}")/elan-init.sh"
echo "a620ff1641616222c8d37c54845492004bb84d6877cdbc944dd65c1aa685bf53  $script" | shasum -a 256 -c -
sh "$script" -y --default-toolchain none
echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
