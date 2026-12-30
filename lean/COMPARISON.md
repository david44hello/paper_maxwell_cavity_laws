# Comparing statements and proofs

[RegistryChallenge.lean](RegistryChallenge.lean) contains independent definitions and the statements with one open proof per declaration. It imports only Mathlib modules. [RegistrySolution.lean](RegistrySolution.lean) imports the proved library. [comparator.json](comparator.json) selects the theorems to compare. The comparison checks elaborated mathematical statements and their dependencies. The [guide](WHAT_TO_READ.md) describes the interpretation of the hypotheses in the paper.

## Standard run

Use Lean and Mathlib 4.37.1. In the directory of this file, with a local copy of the dependencies, run the following commands.

```sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake exe cache get
lake --no-cache build
lake --no-cache comparator --config=comparator.json
```

This command uses Lean’s default kernel and the bundled nanoda.

## Additional checks

To run the bundled paranoid checks, remove the separate nanoda switch in a temporary copy. Lean 4.37.1 already selects that checker in this mode.

```sh
jq 'del(.enable_nanoda)' comparator.json > paranoid.json
lake --no-cache comparator --config=paranoid.json --paranoid
```

To use four workers each for con-leche and con-ron, supply the external checkers explicitly instead. The following replay also runs a separately installed nanoda 0.4.32. Set `NANODA0432` to its absolute executable path.

```sh
bin="$(lean --print-prefix)/bin"
jq --arg paths "PATH=$bin:/usr/bin:/bin" --arg separate "${NANODA0432:?}" '
  del(.enable_nanoda) | .external_kernels = {
    "leanchecker-paranoid": ["env", $paths, "leanchecker-paranoid", "--from-export"],
    "lean4lean": ["env", $paths, "lean4lean", "--import"],
    "nanoda": ["nanoda_bin"],
    "con-leche": ["con-leche", "--jobs=4"],
    "con-ron": ["con-ron", "--jobs=4"],
    "nanoda0432": [$separate]
  }' comparator.json > extended.json
lake --no-cache comparator --config=extended.json
```

Only a completed run establishes acceptance by the named checkers. The warnings about open proofs in the challenge correspond to statements supplied for comparison. The solution library contains no such openings.

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
