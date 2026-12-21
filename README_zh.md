# 一个平方数在本原等差列中的三种位置

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![Dependencies](https://img.shields.io/badge/Dependencies-Mathlib-informational.svg)](lean/dependencies.json)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-brightgreen.svg)](lean/Audit.log)
[![License](https://img.shields.io/badge/License-Apache--2.0-lightgrey.svg)](LICENSE)

[English](README.md) · [英文论文](paper/square_roles.pdf) · [中文论文](paper/square_roles_zh.pdf) · [复验指南](verify/AGENT_VERIFY_GUIDE.md) · [总仓库](https://github.com/xiao-qiu-qiu/lean4-open-problems/blob/main/README_zh.md)

设平方数 $N=x^2$ 分别是三条递增三项平方等差列的首项、中项和末项。依次记三条公差为 $D,M,F$，令 $T=\max(D,M,F)$。要求每列内部各项两两互素，任意两条公差的最大公因数都恰为 $24$。

**最优指数为 $7/8$。** 每个这样的构型都满足 $T^4>x^7$。反过来，存在任意大的 $x$，使七个平方数互异，且

$$
x^7<T^4\le 250000\,x^7.
$$

下界使用素数 $5$ 处的局部障碍。互素条件可以放宽为 $x$ 与每条公差互素，且 $\gcd(D,M)$ 和 $\gcd(M,F)$ 均不被 $5$ 整除。[下界与局部版本](lean/src/RoleFloor.lean)

构造从 Pell 曲线 $p^2-2q^2=1$ 出发。把每个多项式与 $q\mapsto-q$ 下的共轭相乘，六组公因数约束便归结为六条一元 Bézout 恒等式。沿 Pell 轨道回到种子 $(3,2)$ 的剩余类，便能在根不断增大的同时保持精确的最大公因数。[无穷族](lean/src/RoleTripleFamily.lean) · [Pell 轨道](lean/src/RoleTripleOrbit.lean) · [范数恒等式](lean/src/RoleTripleNorms.lean) · [大小估计](lean/src/RoleShape.lean)

## 离线内核复验

安装官方 Lean 4.36.0 和 Python 3.10 或以上版本。下载对应 Release 的跨平台内核包，校验压缩包摘要。解压后在根目录运行下列命令。

```sh
python -I -B verify/replay.py --bin /path/to/lean-4.36.0/bin
```

**[SquareRoles-4.36.0-kernel.zip](https://github.com/xiao-qiu-qiu/square-progression-roles-lean/releases/tag/v1.0.0)** · 9.21 MB · Mathlib

- 压缩包 SHA-256 为 `a7aa0df0a762b695582f2d19a95d6e1692bea3bbe902caff3d9277e1ae9d5306`。
- 审计覆盖 13 个本地模块和 3 个原生目标，导出闭包含 4,141 条定理记录。传递公理为 `Classical.choice, Quot.sound, propext`。
- [类型与公理](lean/Audit.log) · [源码构建](lean/README.md) · [解压后回放](lean/extracted-replay.log)

脚本核对摘要、定理和公理清单，在空工作目录中清除 `LEAN_PATH` 后调用 `leanchecker --from-export`。成功时输出 `Lean default kernel accepts the solution` 和 `leanchecker exit 0`。

## 贡献说明

人类负责选题和组织。本仓新增的数学推导、Lean 形式化、论文与复验工具主要由人工智能系统完成。引用的定理、已有构造和外部源码的贡献归各自作者。复验记录来自本项目的本地运行。
