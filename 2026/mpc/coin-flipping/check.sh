#!/bin/sh
set -eu
cd "$(dirname "$0")/Lean"
python3 -B verify.py
python3 -B checks/check_two_blocks.py
