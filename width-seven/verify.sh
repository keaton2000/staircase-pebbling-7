#!/bin/sh
set -eu
cd "$(dirname "$0")"
if [ "$(uname -s)" = Darwin ]; then
  export LEAN_CC=/usr/bin/cc
  export LIBRARY_PATH="$(lean --print-prefix)/lib${LIBRARY_PATH:+:$LIBRARY_PATH}"
  export MACOSX_DEPLOYMENT_TARGET=15.0
fi
lake build AllLengths
