# A square in all three positions of primitive progressions

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![Dependencies](https://img.shields.io/badge/Dependencies-Mathlib-informational.svg)](lean/dependencies.json)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](lean/Audit.log)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey.svg)](LICENSE)

[中文说明](README_zh.md) · [English paper](paper/square_roles.pdf) · [Chinese paper](paper/square_roles_zh.pdf) · [Verification guide](verify/AGENT_VERIFY_GUIDE.md) · [Project index](https://github.com/xiao-qiu-qiu/lean4-open-problems)

Let $N=x^2$ occur first, in the middle and last in three increasing progressions of three positive squares. Write $D,M,F$ for their common differences, respectively, and $T=\max(D,M,F)$. Require the terms within each progression to be pairwise coprime and the gcd of each pair of differences to be exactly $24$.

**The sharp exponent is $7/8$.** Every such triple satisfies $T^4>x^7$. Conversely, for every threshold there is a larger $x$ for which all seven squares are distinct and

$$
x^7<T^4\le 250000\,x^7.
$$

The lower bound uses a local obstruction at $5$. It still holds if one only assumes that $x$ is coprime to each difference and that neither $\gcd(D,M)$ nor $\gcd(M,F)$ is divisible by $5$. [Lower bound and local version](lean/src/RoleFloor.lean)

The construction starts on the Pell conic $p^2-2q^2=1$. Multiplying each polynomial by its conjugate under $q\mapsto-q$ reduces the gcd checks to six univariate Bézout identities. Returning to the residue class of $(3,2)$ preserves the exact gcds while the roots grow. [Infinite family](lean/src/RoleTripleFamily.lean) · [Pell orbit](lean/src/RoleTripleOrbit.lean) · [Norm identities](lean/src/RoleTripleNorms.lean) · [Size estimate](lean/src/RoleShape.lean)

## Offline kernel replay

Install official Lean 4.36.0 and Python 3.10 or later. Download the binary-free kernel bundle from the tagged release, check the archive digest and run this command at the extracted root.

```sh
python -I -B verify/replay.py --bin /path/to/lean-4.36.0/bin
```

**[SquareRoles-4.36.0-kernel.zip](https://github.com/xiao-qiu-qiu/square-progression-roles-lean/releases/tag/v1.0.0)** · 9.21 MB · Mathlib

- Archive SHA-256 is `a7aa0df0a762b695582f2d19a95d6e1692bea3bbe902caff3d9277e1ae9d5306`.
- The audit covers 13 local modules and 3 native targets. The export contains 4,141 theorem entries. Its axioms are `Classical.choice, Quot.sound, propext`.
- [Statement and axiom audit](lean/Audit.log) · [Source build](lean/README.md) · [Extracted replay](lean/extracted-replay.log)

The script checks the digest, theorems and axioms and runs `leanchecker --from-export` in an empty working directory with `LEAN_PATH` unset. Successful replay prints `Lean default kernel accepts the solution` and `leanchecker exit 0`.

## Contributions

The new arguments, Lean formalization, manuscripts and verification tooling were developed primarily by AI systems under human direction. The cited results, earlier constructions and imported source code belong to their respective contributors. The verification logs record local runs by this project.
