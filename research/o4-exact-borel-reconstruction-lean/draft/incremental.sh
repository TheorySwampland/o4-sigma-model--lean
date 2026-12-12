#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
while read -r checksum path; do
    artifact="output/.lake/build/lib/lean/${path%.lean}.olean"
    if test -s "$artifact" && test "$artifact" -nt "output/$path"; then continue; fi
    printf '\nChecking %s\n' "$path"
    uv run --no-project draft/queue.py emit "$path" </dev/null
done < input/upstream/original.sha256
