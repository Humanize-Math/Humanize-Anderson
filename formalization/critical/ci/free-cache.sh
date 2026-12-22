#!/usr/bin/env bash
# Read-only checks. Never change the repository's billing or storage settings.
set -euo pipefail

api="repos/$GITHUB_REPOSITORY"
gh api "$api" | jq -e '.visibility == "public"' >/dev/null
if response=$(gh api -H 'X-GitHub-Api-Version: 2026-03-10' \
              "$api/actions/cache/storage-limit" 2>"$RUNNER_TEMP/limit-error"); then
  jq -e '.max_cache_size_gb | type == "number" and . > 0 and . <= 10' <<<"$response" >/dev/null
elif grep -Fq '(HTTP 402)' "$RUNNER_TEMP/limit-error" &&
     grep -Fqi 'valid payment method' "$RUNNER_TEMP/limit-error"; then
  # The paid limit API is unavailable on accounts without a payment method.
  # GitHub enforces the included cap by evicting the oldest caches.
  echo 'Paid cache expansion unavailable. Using the included Actions cache.'
else
  cat "$RUNNER_TEMP/limit-error" >&2
  exit 1
fi

# Check all branches, including the Part I caches. Refuse an over-limit repo.
used=$(gh api --paginate "$api/actions/caches?per_page=100" \
       --jq '.actions_caches[].size_in_bytes' | jq -s 'add // 0')
echo "Current repository cache usage: $used bytes"
(( used <= 10 * 1024 * 1024 * 1024 ))
