#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
source ./env.sh
export SOURCE_DATE_EPOCH=1797638400
lean --version
lake build
lake env lean Audit.lean > axioms.txt
python3 verify.py | tee verification.txt
tectonic -C -Z deterministic-mode --keep-logs main.tex
if grep -E 'Overfull|Underfull|Warning|undefined references' main.log; then
    echo 'Review typesetting warnings' >&2
    exit 1
fi
rm main.log
pages=$(pdfinfo main.pdf | awk '/^Pages:/ {print $2}')
test "$pages" = 11
echo "PASS  $pages pages"
if { cat main.tex; pdftotext main.pdf -; pdfinfo main.pdf; } |
    grep -Ei '/home/|/mnt/|/Users/|[[:alpha:]]:\\|\bD-[0-9]{4}([^0-9]|$)|d0[0-9]{3}|_[0-9]{4}'; then
    echo "Review manuscript for local identifiers" >&2
    exit 1
fi
sha256sum --check SHA256SUMS.txt
