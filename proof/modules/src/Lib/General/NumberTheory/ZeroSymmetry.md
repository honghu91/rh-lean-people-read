# Dirichlet L 函数的零点对称性

记 $L(s,\chi)$ 为普通 Dirichlet $L$ 函数，$\gamma_\chi(s)$ 为其 Gamma 因子，$\Lambda_\chi(s)$ 为完备化函数。本文沿用 Lean 的取值约定，在 Gamma 因子的极点处为它赋值 $0$。

## 欧拉因子与本原特征标

### L14 prod_euler_factor_ne_zero

若 $\sigma=\operatorname{Re}s\ne0$，则对任意素数 $p$，$1-\chi(p)p^{-s}$ 非零。若 $\chi(p)=0$，因子等于 $1$；其余情形下 $|\chi(p)|=1$，故 $|\chi(p)p^{-s}|=p^{-\sigma}\ne1$，仍不能等于 $1$。有限多个非零因子的乘积非零，空积也非零。因此结论对任意 $M$ 的素因子集成立。 [Lean 源码 · 从单个欧拉因子到有限乘积](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FZeroSymmetry.lean&view=source&end=17#L11)

### L21 exists_isPrimitive_changeLevel_eq

设 $\chi$ 为模 $N\ge1$ 的特征标。取 $M$ 为 $\chi$ 的导子，它是 $N$ 的正约数。由导子的最小性，下降到模 $M$ 得到的 $\psi$ 为本原特征标；其从模 $M$ 提升回模 $N$ 等于 $\chi$。Lean 直接用特征标导子和本原部分的现成引理。 [Lean 源码 · 导子非零、本原性与提升等式](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FZeroSymmetry.lean&view=source&end=23#L19)

## 反射零点

### L27 LFunction_one_sub_eq_zero

**命题。** 设 $N\ge1$、$\operatorname{Re}s\ne0$、$s\ne1$ 且 $L(s,\chi)=0$。那么 $\gamma_\chi(s)=0$ 或 $L(1-s,\chi^{-1})=0$。

**证明。** 取诱导 $\chi$ 的本原特征标 $\psi\bmod M$。由提升模数的 $L$ 函数公式，$L(s,\chi)$ 由 $L(s,\psi)$ 乘有限个欧拉因子得到；这些因子在 $\operatorname{Re}s\ne0$ 时非零，故 $L(s,\psi)=0$。$\chi$ 和 $\psi$ 在 $-1$ 处同值，故 Gamma 因子相同。若 $\gamma_\chi(s)=0$，已经得到第一个结论。否则，因 $s\ne0$，有 $L(s,\psi)=\Lambda_\psi(s)/\gamma_\psi(s)$，从而 $\Lambda_\psi(s)=0$。 [Lean 源码 · 化为本原特征标并保持奇偶性](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FZeroSymmetry.lean&view=source&end=33#L27) · [Mathlib 源码 · 提升模数的公式](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/LSeries/DirichletContinuation.lean#L146-L155) · [Mathlib 源码 · 完备化与 Gamma 因子的关系](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/LSeries/DirichletContinuation.lean#L254-L263)

逆特征标 $\psi^{-1}$ 的导子与 $\psi$ 相同，也是本原的。对 $\psi^{-1}$ 用完备化函数方程，

$$
\Lambda_{\psi^{-1}}(1-s)=M^{s-1/2}\varepsilon(\psi^{-1})\Lambda_\psi(s)=0.
$$

由于 $1-s\ne0$，可以在该点用普通函数等于完备化函数除以 Gamma 因子的公式。分子为零，所以 $L(1-s,\psi^{-1})=0$；公式采用 Lean 的全定义除法，即 Gamma 因子取零时该商仍为零。最后 $\chi^{-1}$ 由 $\psi^{-1}$ 提升得到，乘上相应欧拉因子后仍为零。 [Lean 源码 · 逆特征标的反射与提升](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FZeroSymmetry.lean&view=source&end=33#L29) · [Mathlib 源码 · 本原特征标的函数方程](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/LSeries/DirichletContinuation.lean#L281-L287)
