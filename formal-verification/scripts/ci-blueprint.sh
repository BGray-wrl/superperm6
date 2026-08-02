#!/usr/bin/env bash

set -euo pipefail

lake exe vbp discover >/dev/null
lake exe vbp build
lake exe vbp check

test -f _out/site/html-multi/index.html
test -f _out/site/html-multi/-verso-data/blueprint-manifest.json
test -f _out/site/html-multi/-verso-data/blueprint-html-cache.json
