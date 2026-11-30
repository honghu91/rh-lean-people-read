# 分离线性形式、超度量矩阵估计与全纯消失

### L11 tensor_eq_zero_of_separating

设 $R$ 是主理想整环，$V$ 是无挠 $R$ 模，线性形式 $f_i:U\to R$ 的公共核为零。设 $Z\in U\otimes_R V$ 满足 $(f_i\otimes1)Z=0$ 对每个 $i$ 成立。用 $Z$ 的一个有限纯张量展开，把其右因子放进有限生成子模 $W\subseteq V$，并取 $Z$ 在 $U\otimes_R W$ 中的一个原像。$W$ 无挠，因而是有限自由模。取基 $(w_j)$，把原像写作 $\sum_j u_j\otimes w_j$。对每个 $i$，有 $\sum_j f_i(u_j)w_j=0$ 在 $V$ 中成立。因 $W\hookrightarrow V$ 为单射，基的线性无关给出各 $f_i(u_j)=0$。公共核条件推出各 $u_j=0$，所以 $Z=0$。[Lean 源码 · 证明](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSubmersionZero.lean&view=source&end=19#L9)

### L23 norm_mulVec_le

设 $K$ 是超度量赋范域，有限矩阵 $M$ 的各条目范数至多为 $c\ge0$。在上确界范数下，第 $i$ 个分量 $\sum_j M_{ij}x_j$ 的范数，由超度量三角不等式，至多为各项范数的最大值，进而至多 $c\|x\|_\infty$。再对行取上确界，得 $\|Mx\|_\infty\le c\|x\|_\infty$。空和为零，仍满足同一上界。[Lean 源码 · 证明](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSubmersionZero.lean&view=source&end=26#L21)

### L30 eq_zero_of_submersion

设 $E,F$ 是复 Banach 空间，$G:F\to\mathbb C$ 全纯，$f:E\to F$ 在 $a$ 严格可微且导数满射。若 $G\circ f$ 在 $a$ 附近为零，严格可微映射的满射导数定理给出 $f_*(\mathcal N(a))=\mathcal N(f(a))$。故 $G$ 在 $f(a)$ 附近为零。复 Banach 空间连通，对 $G$ 和零函数应用全纯恒等定理得到 $G(y)=0$ 对每个 $y\in F$ 成立。[Lean 源码 · 证明](/?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSubmersionZero.lean&view=source&end=34#L28)
