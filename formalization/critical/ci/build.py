"""Compile complete batches, leaving the three audits to a fresh final job."""

import json
import os
from pathlib import Path
import subprocess
import time

BUILD = Path(".lake/build")
STATE = BUILD / "critical-progress.json"
BUDGET = 250 * 60  # leave time to finish a batch and compress the checkpoint


def require_outputs(modules):
    for name in modules:
        path = BUILD / "lib/lean" / (name.replace(".", "/") + ".olean")
        if not path.is_file() or path.stat().st_size == 0:
            raise RuntimeError(f"Missing compiled module {path}")


def main():
    start = time.monotonic()
    stage = int(os.environ["STAGE"])
    plan = Path(os.environ["RUNNER_TEMP"]) / "plan"
    files = sorted(plan.glob("*.modules"), key=lambda p: int(p.stem))
    batches = [p.read_text().splitlines() for p in files]
    if not batches or not all(batches):
        raise RuntimeError("Missing or empty batch")
    total = sum(map(len, batches))
    sha = os.environ["GITHUB_SHA"]
    run = os.environ["GITHUB_RUN_ID"]
    attempt = os.environ["GITHUB_RUN_ATTEMPT"]
    key = f"critical-v1-Linux-X64-{run}-{attempt}-{stage}"
    done = 0

    # A previous workflow's cache may speed up Lake, but can never skip a
    # batch. Only a checkpoint passed directly by this run can advance done.
    if stage != 1:
        state = json.loads(STATE.read_text())
        if (state["checkpoint"] != os.environ["PREVIOUS"] or
                state["sha"] != sha or state["run"] != run):
            raise RuntimeError("Checkpoint does not belong to this run and commit")
        done = state["done"]
        if not 0 < done <= len(batches):
            raise RuntimeError("Invalid checkpoint")
        require_outputs(m for batch in batches[:done] for m in batch)
    if stage == 0:
        if done != len(batches):
            raise RuntimeError(f"Only {done} of {len(batches)} batches completed")
        print(f"Verified the presence of all {total} compiled dependencies at {sha}")
        return

    first = done
    while done < len(batches):
        batch = files[done]
        targets = batch.with_suffix(".targets").read_text().splitlines()
        if not targets or not all(t.startswith("+") for t in targets):
            raise RuntimeError(f"Invalid target list for {batch}")
        print(f"Batch {done + 1}/{len(batches)} with {len(batches[done])} modules", flush=True)
        subprocess.run(["lake", "--quiet", "build", *targets], check=True)
        require_outputs(batches[done])
        done += 1
        elapsed = time.monotonic() - start
        print(f"Completed batch {done} after {elapsed / 60:.1f} minutes", flush=True)
        if elapsed >= BUDGET:
            break

    STATE.write_text(json.dumps(dict(checkpoint=key, sha=sha, run=run, done=done)))
    with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as out:
        print(f"checkpoint={key}", file=out)
        print(f"complete={str(done == len(batches)).lower()}", file=out)
    with open(os.environ["GITHUB_STEP_SUMMARY"], "a", encoding="utf-8") as out:
        count = sum(map(len, batches[:done]))
        print(f"Checked batches {first + 1}–{done}. "
              f"Progress: {count} of {total} modules before the audits.", file=out)


if __name__ == "__main__":
    main()
