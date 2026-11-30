# 在素数剩余类环中拆分求和

## 零元与单位

### L7 sum_eq_add_sum_units

设 $p$ 为素数，$f:\mathbb Z/p\mathbb Z\to V$，且 $V$ 为加法交换幺半群。有限和先拆出 $0$ 的贡献。由于 $\mathbb Z/p\mathbb Z$ 是域，余下的非零元通过取底层元素与单位群一一对应。对余下的和作这一重编号，得到

$$
\sum_{a\bmod p}f(a)=f(0)+\sum_{u\in(\mathbb Z/p\mathbb Z)^\times} f(u).
$$

[Lean 源码 · 拆出零项并用单位群重编号](/?file=src%2FLib%2FGeneral%2FAlgebra%2FSumOverUnits.lean&view=source&end=9#L7)
