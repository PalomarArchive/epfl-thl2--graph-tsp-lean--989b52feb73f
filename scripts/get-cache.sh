#!/usr/bin/env bash
# Download prebuilt outputs of Mathlib and cslib-frontier, so that `lake build` doesn't compile
# them. CSLib has no published cache; the parts of it that are needed compile in a few minutes. A
# cache miss is not an error: `lake build` then compiles what is missing.
set -eu
cd "$(dirname "$0")/.."
lake exe cache get
# The cache of cslib-frontier, declared in lakefile.toml, holds its whole library, of which only a
# part is needed. So only its mappings are downloaded here, and `lake build` downloads the outputs
# it needs.
lake cache get --service=complexitylib --repo=cslib-community/complexitylib \
    --package=cslib-frontier --mappings-only ||
  echo "note: no cached cslib-frontier outputs; lake build will compile them" >&2
