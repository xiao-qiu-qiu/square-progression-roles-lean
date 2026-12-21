# Verification guide

## Inspect the mathematical statements

Read [the audit](../lean/verify/Audit.lean) and [its recorded output](../lean/Audit.log). Check the order of the quantifiers, definitions used in the signatures, and the boundary cases against the paper. Every theorem in this table has an empty list of universe parameters. Each count is the number of distinct constants used directly in the type. Their source modules lie in Init, Lean, Std or Mathlib.

| Theorem | Standard constants |
|---|---:|
| `SquareRoles.role_floor` | 18 |
| `SquareRoles.role_floor_of_mod_five` | 21 |
| `SquareRoles.role_family` | 28 |

The local audit covered 13 modules, 256 declarations and 227 theorems. The export includes 4,141 theorem entries across the full proof closure. Its axioms are `Classical.choice, Quot.sound, propext`.

## Independently replay the proof

1. Obtain Python 3.10+ and official Lean 4.36.0, revision `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.
2. Download `SquareRoles-4.36.0-kernel.zip` from the [tagged release](https://github.com/xiao-qiu-qiu/square-progression-roles-lean/releases/tag/v1.0.0). Its SHA-256 is `a7aa0df0a762b695582f2d19a95d6e1692bea3bbe902caff3d9277e1ae9d5306`.
3. Extract it and run the command below from the extracted root. Use a short extraction path on Windows for long module names.

```sh
python -I -B verify/replay.py --bin /path/to/lean-4.36.0/bin
```

The standalone script verifies the stream checksum, export version, axioms and named theorem entries. It starts the default Lean kernel checker in an empty working directory with LEAN_PATH unset. For an inventory check alone use `--inspect-only`.

- `SquareRoles.jsonl` has 53,950,977 bytes. Its SHA-256 is `cb99f0ea5e2a63e97c8de92b01993b467b834c0bc9059b47d2f39b1792360917`.
- The last messages include `Lean default kernel accepts the solution` and `leanchecker exit 0`.
- Recorded checks are available for the [initial export](../lean/replay.log) and the [extracted copy](../lean/extracted-replay.log).

## Rebuild from the Lean sources

Follow [the build instructions](../lean/README.md) using Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, the [package revisions](../lean/dependencies.json) and the [source manifest](../lean/sources.json). A fresh build verifies the statements against the source files. A replay checks the supplied export.
