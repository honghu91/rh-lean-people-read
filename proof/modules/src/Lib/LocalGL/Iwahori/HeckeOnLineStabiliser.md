# 首坐标线的稳定群与一个 Hecke 算子

### L17 exists_clear_first_row

设 $g$ 属于保持剩余域首坐标线的整子群。其约化为块上三角可逆矩阵，故 $g^{-1}$ 的左上角元是单位。取 $u$，仅把单位矩阵的第一行换成 $g^{-1}$ 第一行除以该元所得的行。新第一行的首项为 $1$，其余项整，故约化为上三角幺幂阵，从而 $u$ 属于 pro-$p$ Iwahori。$ug$ 的首行是 $(g^{-1})_{00}^{-1}$ 倍的单位首行，所有非对角项为零。 [Lean 源码 · 用归一化的逆矩阵首行构造 $u$](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeOnLineStabiliser.lean&view=source&end=21#L15)

### L25 parahoricEigenspace

给定块抛物型子群 $P_f$ 及复值函数 $c$，取子空间

$$
\{y:\rho(i)y=y\ (i\in I),\quad \rho(k)y=c(k)y\ (k\in P_f)\}.
$$

它是 pro-$p$ Iwahori 的固定空间与所有给定标量方程的共同解空间的交。各方程齐次线性，故交仍为子空间。 [Lean 源码 · 固定空间及各标量方程的交](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeOnLineStabiliser.lean&view=source&end=26#L23)

### L31 heckeCoset_mem_parahoricEigenspace

设 $P$ 为保持剩余域首坐标线的整子群，$I$ 为 pro-$p$ Iwahori。给定光滑表示及均匀化元 $\varpi$，令 $t=\operatorname{diag}(\varpi,1,\ldots,1)$。设 $y$ 被 $I$ 固定，且 $\rho(k)y=\chi(k_{00})y$ 对每个 $k\in P$ 成立。要证明 $I t I$ 的 Hecke 作用保持这两个条件。零向量的结论直接成立。

对 $y\ne0$，$P$ 在直线 $\mathbb C y$ 上作用，其固定 $y$ 的子群 $S$ 正规且包含 $I$。平滑性给 $S$ 开，故在紧 $P$ 中亦闭且紧。记 $P_I,P_S$ 为相应的归一化平均。对 $k\in P$，$\rho(k)P_S\rho(t)y$ 被 $S$ 固定，也被 $I$ 固定，故可在前面添加 $P_I$。于是只需在 $h\in S$ 的平均中计算 $P_I\rho(kht)y$。 [Lean 源码 · 构造正规稳定群并在其平均前插入 $I$ 平均](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeOnLineStabiliser.lean&view=source&end=43#L34)

取 $u\in I$ 清去 $kh$ 首行的非对角项，令 $p=ukh$。由于归一化平均满足 $P_I\rho(u)=P_I$，把 $kh$ 换成 $p$ 不改结果。$t^{-1}pt$ 只会把首行非对角条目除以 $\varpi$、将首列非对角条目乘以 $\varpi$，并保持对角。首行所除条目已为零，故 $t^{-1}pt\in P$ 且其首项仍为 $p_{00}$。因此 $\rho(t^{-1}pt)y=\rho(p)y=\rho(k)y$。后一式用到 $h$ 与 $u$ 固定 $y$，而 $k$ 按标量作用。于是每个被积项都等于 $P_I\rho(t)\rho(k)y$，得到 [首行消元引理](/proof/notes?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeOnLineStabiliser.lean#l17-exists_clear_first_row)

$$
\rho(k)P_S\rho(t)y=P_I\rho(t)\rho(k)y.
$$

取 $k=1$ 得 $P_S\rho(t)y=P_I\rho(t)y$，再代回即知后者按原来的 $\chi(k_{00})$ 作用且仍被 $I$ 固定。Hecke 算子在 $I$ 固定向量上等于 $q^{N-1}P_I\rho(t)$，故同样保持所需空间。 [Lean 源码 · 清首行后共轭，代回特征方程](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeOnLineStabiliser.lean&view=source&end=51#L43) · [首坐标均匀化元的 Hecke 和与归一化平均](/proof/notes?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean#l64-heckecoset_mulsingle_zero_eq)

[Lean 源码](/?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeOnLineStabiliser.lean&view=source&end=51#L31)
