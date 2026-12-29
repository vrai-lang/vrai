#!/bin/sh
# The BEAM FFI supplies a trace file. Other readers pipe the same bytes on stdin.
set -eu
if [ "$3" != "-" ]; then
    exec < "$3"
fi
read -r status
cat
exit "$status"
