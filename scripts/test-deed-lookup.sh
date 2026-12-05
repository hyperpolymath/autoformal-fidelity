#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# test-deed-lookup.sh: run the REAL deed-lookup text of the Canon lockstep step
# in dogfood-gate.yml against a stub `gh`. Positive: a repo named
# Autoformal-Fidelity whose root holds autoformal-fidelity_chora.deed passes.
# Negative: no deed, or two deeds, exits 1.
set -euo pipefail
here="$(cd "$(dirname "$0")/.." && pwd)"
wf="$here/.github/workflows/dogfood-gate.yml"
tmp="$(mktemp -d)"; trap 'rm -rf "$tmp"' EXIT
# The step text from "DEED=" to the end of the deed fetch.
awk '/DEED="\$RUNNER_TEMP\/repo.deed"/{on=1} on{print} /^          fi$/ && on && ++c==3{exit}' "$wf" \
  | sed 's/^          //' > "$tmp/lookup.sh"
[[ -s "$tmp/lookup.sh" ]] || { echo "FAIL: lookup text not found in $wf"; exit 1; }
mkdir "$tmp/bin"
cat > "$tmp/bin/gh" <<'SHIM'
#!/usr/bin/env bash
# list call: print the stub root listing through the real --jq filter; fetch call: print a deed
case "$*" in
  *"contents?ref="*) jq -r "$SHIM_JQ" < "$SHIM_ROOT" ;;
  *) echo "(deed)" ;;
esac
SHIM
chmod +x "$tmp/bin/gh"
command -v jq >/dev/null || { echo "FAIL: jq needed"; exit 1; }
run() { # $1=root json; prints DEED_NAME line or fails
  printf '%s' "$1" > "$tmp/root.json"
  SHIM_ROOT="$tmp/root.json" RUNNER_TEMP="$tmp" REPO="hyperpolymath/Autoformal-Fidelity" HEAD_SHA=0123456789abcdef \
  SHIM_JQ='.[] | select(.type == "file") | .name | select(endswith("_chora.deed"))' \
  PATH="$tmp/bin:$PATH" bash -c "set -euo pipefail; $(cat "$tmp/lookup.sh"); echo \"DEED_NAME=\$DEED_NAME\""
}
fail=0
out="$(run '[{"type":"file","name":"autoformal-fidelity_chora.deed"},{"type":"dir","name":"src"}]' 2>&1)" || fail=1
case "$out" in *"DEED_NAME=autoformal-fidelity_chora.deed"*) echo "ok positive";; *) echo "FAIL positive: $out"; fail=1;; esac
if run '[{"type":"file","name":"README.adoc"}]' >/dev/null 2>&1; then echo "FAIL negative (no deed) exited 0"; fail=1; else echo "ok negative: no deed exits non-zero"; fi
if run '[{"type":"file","name":"a_chora.deed"},{"type":"file","name":"b_chora.deed"}]' >/dev/null 2>&1; then echo "FAIL negative (two deeds) exited 0"; fail=1; else echo "ok negative: two deeds exits non-zero"; fi
exit "$fail"
