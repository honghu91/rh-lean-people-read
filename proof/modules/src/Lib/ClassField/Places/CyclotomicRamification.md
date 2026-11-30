# 局部惯性实现圆分特征值

### L14 exists_cyclotomicGp_eq_of_isClosed

局部绝对 Galois 群紧，故闭子集 $S$ 紧。圆分特征连续，所以 $S$ 的像在 $\mathbb Z_p$ 中闭。对每个 $k$ 取原始 $p^{k+1}$ 次单位根 $\zeta$。假设给 $g_k\in S$ 使 $g_k\zeta=\zeta^a$，因而其圆分特征模 $p^{k+1}$ 同余于 $a$。于是对应的特征值以 $p$-进距离趋于 $a$。闭性给出 $a$ 属于像，即存在同一个 $g\in S$ 实现该值。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicRamification.lean&view=source&end=21#L14)

### L25 exists_inertia_cyclotomicGp_eq

令 $\zeta$ 为原始 $p^{k+1}$ 次单位根，$d=\varphi(p^{k+1})$。原始单位根减 $1$ 的集合至多有 $d$ 个元素，并包含 $\zeta-1$ 的惯性轨道。`norm_zeta_sub_one_pow` 说明 $\zeta-1$ 的赋值的 $d$ 次幂是均匀元 $p$ 的赋值。因 $(a,p)=1$，$\zeta^a$ 也原始，所以 $\zeta^a-1$ 在该集合内。由 `exists_inertia_smul_eq_of_orbit_subset`，有惯性元素将 $\zeta-1$ 送到 $\zeta^a-1$，也就将 $\zeta$ 送到 $\zeta^a$。惯性群闭，对它应用 L14 即得所求。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicRamification.lean&view=source&end=30#L25)
