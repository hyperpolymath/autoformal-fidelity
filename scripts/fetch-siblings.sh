#!/usr/bin/env bash
# SPDX-License-Identifier: MPL-2.0
# Fetch the sibling repositories at pinned commits (pattern: residual-evidence-types).
#   resource-algebra    the Prelude and the Loss grade
#   choreographic-types K-CUT-LOSS (Choreographic.KCut), for Fidelity.KCutLink
# Both are checked here against the one resource-algebra commit pinned below.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
RESOURCE_ALGEBRA_COMMIT="${RESOURCE_ALGEBRA_COMMIT:-e0a91ad4095b2eb6263a3bb7923df010452fd2f1}"
CHOREOGRAPHIC_TYPES_COMMIT="${CHOREOGRAPHIC_TYPES_COMMIT:-f47cb81939963721a521986c510c5b8d6f642d3b}"
mkdir -p _build/dependencies

# fetch_pinned <repository> <commit>
fetch_pinned() {
  local repo="$1" commit="$2"
  local dir="_build/dependencies/$repo"
  if [[ ! -d "$dir" ]]; then
    git clone --quiet "https://github.com/hyperpolymath/$repo.git" "$dir"
  fi
  git -C "$dir" fetch --quiet origin
  git -C "$dir" checkout --quiet "$commit"
  echo "$repo at $(git -C "$dir" rev-parse --short HEAD)"
}

fetch_pinned resource-algebra    "$RESOURCE_ALGEBRA_COMMIT"
fetch_pinned choreographic-types "$CHOREOGRAPHIC_TYPES_COMMIT"
