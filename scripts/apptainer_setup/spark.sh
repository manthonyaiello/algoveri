#!/usr/bin/env bash
# Build the pinned SPARK verifier image in the current directory.
set -euo pipefail
apptainer build --fakeroot spark.sif "$(dirname "$0")/spark.def"
