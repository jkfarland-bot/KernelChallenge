#!/bin/bash
# accept.sh <problem> <Submission.lean>
# Runs the organizers' local judge (evaluation/run.py, stock timer) on a submission file.
# Acceptance: every case line reads OK.
set -e
KIT=$(cd "$(dirname "$0")" && pwd); . "$KIT/.work"
SUB=$(realpath "$2")
export PATH=$HOME/.elan/bin:$PATH
cd "$WORK/lkc"
python3 evaluation/run.py --problem "$1" --submission "$SUB" --timeout 600 2>&1 | tee "$WORK/accept_$1.log" \
  | grep -E "accepted|rejected|error|reason|OK|FAIL|TIMEOUT|n=" | head -40
(git status --short | grep -q .) && echo "note: the organizers' repository has local changes" || echo "repository clean"
