# 半线性 Galois 下降与同余级 Hilbert 90

设 $R$ 是交换环，$\sigma$ 是其自同态，$m\in R$。同余级条件要求 $\sigma(m)=m$、$\sigma^p=1$、$p>0$，且存在 $e$ 使 $\sum_{i<p}\sigma^i(e)\equiv1\pmod m$。还要求，对 $0<i<p$，凡是包含所有 $\sigma^i(x)-x$ 的素理想都包含 $m$。因此在任一不含 $m$ 的素理想处，可以用某个 $x$ 区分第 $i$ 个作用和恒等作用。 [同余级条件的定义](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean#l353-istameatlevel)

## 周期作用与同余级条件

### L21 isFixedPt_prod_range

设 $\tau$ 是交换幺半群的自同态，$a_{i+1}=\tau(a_i)$，且 $a_p=a_0$。对 $p>0$，$\tau$ 将 $\prod_{i<p}a_i$ 送到 $\prod_{i<p}a_{i+1}$。后者把原乘积的第一因子移到了最后，交换性给出等式。$p=0$ 时是空乘积。加法版本 fixed_sum 同理。 [Lean 源码 · 移动周期乘积的首项](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=23#L21)

### L25 iterate_mul_apply

令 $T(x)=m\sigma(x)$。第 $0$ 次迭代是恒等映射。若 $T^p(x)=(\prod_{i<p}\sigma^i(m))\sigma^p(x)$，再施加 $T$ 就把现有因子的指数都加一，并在左边补乘 $m$，得同一公式的 $p+1$ 情形。 [Lean 源码 · 扭转算子的幂](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=26#L25)

### L30 isTameAtLevel_gal

设 $\sigma$ 是有限 Galois 群的一个元素，取 $p=\operatorname{ord}(\sigma)$。此时 $\sigma^p=1$ 且 $p>0$。$m=1$ 时迹同余自动成立，且 $1$ 被 $\sigma$ 固定。域的唯一素理想是零理想。若对某个 $0<i<p$，$\sigma^i(x)-x$ 总属于零理想，则 $\sigma^i=1$，与阶的定义矛盾。所以素理想条件成立。 [Lean 源码 · 用阶排除较小的恒等幂](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=33#L28)

### L35 isTameAtLevel_one

恒等作用有周期 $p=1$，固定任意 $m$。取 $e=1$ 便有迹一，且没有整数 $0<i<1$ 需要检查。 [Lean 源码 · 恒等作用的条件](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source#L35)

### L39 IsTameAtLevel.of_skew

设 $\sigma^2=1$、$\sigma(m)=m$，且 $u=x-\sigma(x)$ 是单位。令 $e=xu^{-1}$。因为 $\sigma(u)=-u$，有 $e+\sigma(e)=(x-\sigma(x))u^{-1}=1$。要检查的唯一指数为 $i=1$。若一个素理想包含所有 $\sigma(a)-a$，取 $a=x$ 得它包含单位 $-u$，矛盾。故所给级别的条件成立。 [Lean 源码 · 用可逆差构造迹一元素](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=41#L37)

### L43 isFixedPt_norm

对序列 $a_i=\sigma^i(x)$，有 $a_{i+1}=\sigma(a_i)$。由 $\sigma^p=1$，首尾相等。周期乘积引理给出 $\sigma(\prod_{i<p}\sigma^i(x))=\prod_{i<p}\sigma^i(x)$。 [Lean 源码 · 将乘积引理用于范数](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=44#L43)

## 有限商与超滤极限

### L48 isProfiniteRing_intAdeles

记 $\mathcal U$ 为自然数上的自由超滤。这里的 profinite 性质是，每个序列 $x_j$ 都有唯一的 $L$，使得对任意正整数 $M$，$x_j\equiv L\pmod{MR}$ 对 $\mathcal U$ 中的一组 $j$ 成立。对整有限 adèle 环，紧性使像超滤 $x_*\mathcal U$ 收敛，Hausdorff 性保证极限唯一。$M\widehat{\mathcal O}_E$ 构成零点的邻域基，所以收敛等价于上述逐个 $M$ 的同余。 [极限性质的定义](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean#l358-isprofinitering) · [Lean 源码 · 紧性和整 adèle 的零邻域基](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=54#L46)

### L56 IsProfiniteRing.of_retract

设加法同态 $i:B\to R$、$r:R\to B$ 满足 $ri=\mathrm{id}_B$。对 $B$ 的任一序列，先取其在 $R$ 中的像的极限 $L$，再用 $r$ 把极限推回 $B$。加法同态保持整数倍数，所以 $r(L)$ 满足所有整数模同余。若 $L'$ 是 $B$ 中的另一个极限，则 $i(L')$ 是 $R$ 中的极限，由唯一性 $i(L')=L$，再施加 $r$ 得 $L'=r(L)$。 [Lean 源码 · 加法同态保持同余并传递唯一性](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=59#L56)

### L61 IsProfiniteRing.of_addEquiv_pi

对有限乘积 $R^n$ 的序列逐坐标取极限。对给定的整数模 $M$，各坐标中同余成立的指标集合的交仍属于超滤，所以组装出的向量是模 $M$ 的极限向量。逐坐标的唯一性给出向量的唯一性。再经加法等价 $B\simeq R^n$ 将这个性质传回 $B$。 [Lean 源码 · 坐标极限与加法等价](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=64#L61)

### L68 IsProfiniteRing.eqLocus

在 $m=0$ 时，温和条件给迹为 $1$ 的 $e$。令 $P(x)=\sum_{i<p}\sigma^i(ex)$，周期加法和使其被 $\sigma$ 固定。若 $x$ 已固定，则 $P(x)=(\sum_i\sigma^i(e))x=x$。因此 $P$ 是到固定子环的加法收缩，固定子环继承唯一超滤极限性质。 [加法收缩传递极限性质](/proof/notes?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean#l56-isprofiniteringof_retract) · [Lean 源码 · 将带权迹用作收缩](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=71#L66)

### L77 IsTameAtLevel.of_map

设环同态 $f:R\to B$ 交织 $\sigma$ 与 $\theta$，且 $\theta^p=1$。固定 $m$ 与迹一同余分别通过 $f$ 传给 $f(m)$ 和 $f(e)$。若素理想 $P\subset B$ 包含所有 $\theta^i(b)-b$，其逆像包含所有 $\sigma^i(a)-a$。于是 $m\in f^{-1}P$，即 $f(m)\in P$。这验证了 $\theta$ 在 $f(m)$ 级别的条件。 [Lean 源码 · 通过交织映射与素理想收缩传递](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=79#L73)

### L84 IsTameAtLevel.exists_algHom_of_finite_quotients

设 $R$ 具有上述超滤极限性质，写 $R_j=R/(j!R)$。对 $x=(x_j)_j\in\prod_j R_j$，任选代表 $a_j\in R$，以 $\Lambda(x)$ 表示该序列的超滤极限。对每个正整数 $M$，当 $j\ge M$ 时 $M\mid j!$。因此更换代表时，对超滤中一组 $j$，$a_j$ 模 $M$ 保持相同。对每个 $M$ 都如此，故唯一性保证 $\Lambda(x)$ 与代表的选取无关。 [Lean 源码 · 从各级代表取极限](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=94#L81)

加法、乘法与 $\sigma$ 保持模 $M$ 的同余。将它们逐坐标施于代表，再以极限的唯一性比较两种顺序，得到 $\Lambda$ 是环同态，并与各级的 $\sigma_j$ 交织。常值剩余类序列可用常值序列作代表，因此 $\Lambda$ 是 $R$-代数同态。若某个 $R_j$ 无限，可取一列代表，使它们模 $j!$ 两两不同。该列的极限要求有一组属于自由超滤的指标在模 $j!$ 意义下等于同一个剩余类，但这组指标至多一个，矛盾。所以每个 $R_j$ 有限。各 $\sigma_j$ 的 $p$ 次幂是恒等，再用上一条传递同余级条件。 [Lean 源码 · 验证代数同态、交织性、有限性与作用条件](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=99#L90)

[Lean 源码](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=99#L84)

## 局部张成与矩阵下降

### L104 IsTameAtLevel.exists_smul_mem_span_fixedPoints

设 $\tau$ 是 $R$-模 $V$ 上的 $\sigma$-半线性作用，$\tau^p=1$。给定不含 $m$ 的素理想 $P$。对 $0<j<p$，按素理想条件选 $u_j$，使 $\sigma^j(u_j)-u_j\notin P$。考虑 $R^p$ 中的向量

$$
w_i=\prod_{0<j<p}\bigl(\sigma^j(u_j)-\sigma^i(u_j)\bigr),\qquad 0\le i<p .
$$

对 $i>0$，第 $j=i$ 个因子为零；而 $w_0=r\notin P$，因为每个因子都不属于素理想。映射 $a\mapsto(\sigma^i(a))_{i<p}$ 的像在乘法下封闭且包含 $1$，故其 $R$-线性张成也是包含对角标量的子代数。构造 $w$ 的每个因子都是对角标量减去一个像，所以 $w$ 也在该张成中。 [Lean 源码 · 构造只在第零坐标非零的乘积](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=111#L101)

固定 $v\in V$，对 $w$ 施加 $R$-线性映射 $(b_i)\mapsto\sum_i b_i\tau^i(v)$，结果为 $rv$。对形如 $b_i=\sigma^i(a)$ 的生成向量，结果是 $\sum_i\tau^i(av)$，由 $\tau^p=1$ 得它为不动向量。因此 $rv$ 属于不动向量的 $R$-线性张成。 [Lean 源码 · 用半线性迭代将生成向量化为不动和](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=112#L107)

[Lean 源码](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=112#L104)

### L120 IsTameAtLevel.hilbert90_gl

给定 $c\in\mathrm{GL}_n(R)$，有 $c=I+mY$ 及 $c\sigma(c)\cdots\sigma^{p-1}(c)=I$。定义 $\tau(X)=c\sigma(X)$，其中 $\sigma$ 逐项作用。迭代得到 $\tau^i(X)=c\sigma(c)\cdots\sigma^{i-1}(c)\sigma^i(X)$，故 $\tau^p=1$。又因 $c\equiv I\pmod m$ 且 $\sigma(m)=m$，各 $\tau^i(I)\equiv I\pmod m$。所以

$$
g_0=\sum_{i=0}^{p-1}\tau^i(eI)
$$

是一个不动矩阵，且 $g_0\equiv(\sum_{i<p}\sigma^i(e))I\equiv I\pmod m$。 [Lean 源码 · 迭代公式与第一个同余不动矩阵](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=139#L130)

先设 $R$ 为 Artinian 环。其极大理想只有有限个。在不动且模 $m$ 同余于 $I$ 的矩阵中选 $g$，使集合 $\{Q\in\operatorname{MaxSpec}(R):\det g\notin Q\}$ 极大。若 $\det g=d$ 不是单位，取一个含 $d$ 的极大理想 $P$。必有 $m\notin P$，因为否则 $g\equiv I\pmod P$。将局部张成引理用于列向量上的作用 $v\mapsto c\sigma(v)$，找到 $r\notin P$，使每个 $r e_i$ 都是不动列的线性组合，其中 $e_i$ 是标准基。逐列展开这些组合的行列式 $r^n$。它模 $P$ 非零，故至少有一个由不动列组成的矩阵 $v$ 满足 $\det v\notin P$。 [Lean 源码 · 选极大矩阵并从不动列选出可逆的剩余矩阵](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=151#L135) · [Mathlib 源码 · 极大谱的有限性](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/Artinian/Module.lean#L514-L518)

为把 $v$ 在 $P$ 处拼入 $g$，利用 Artinian 性取 $k,y$ 使 $d^{k+1}y=d^k$。令

$$
N=\prod_{i=0}^{p-1}\sigma^i\bigl((1-d)(1-dy)\bigr).
$$

这个乘积被 $\sigma$ 固定。由于 $d\equiv1\pmod m$，因子 $1-d$ 给出 $m\mid N$。若 $d\notin Q$，在域 $R/Q$ 内可消去 $d^k$，得到 $dy=1$，所以 $N\equiv0\pmod Q$。而在 $P$ 处，恒等式 $g=\tau^i(g)$ 给出 $d=\det(c\sigma(c)\cdots\sigma^{i-1}(c))\,\sigma^i(d)$，前一个因子为单位，故 $\sigma^i(d)\in P$ 对所有 $i$ 成立，进而 $N\equiv1\pmod P$。 [Mathlib 源码 · 主理想幂稳定](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/Artinian/Module.lean#L341-L351) · [Lean 源码 · 建立用于拼接的标量](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=145#L139)

令 $g'=g+N(v-g)$。它仍被 $\tau$ 固定，且仍模 $m$ 同余于 $I$。对原有的每个好极大理想 $Q$，$g'\equiv g\pmod Q$；在 $P$ 处 $g'\equiv v\pmod P$，所以新矩阵在更多极大理想处的行列式非零。与极大选择矛盾，故 $g$ 已可逆。 [Lean 源码 · 拼入新矩阵并得到极大性矛盾](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=156#L149)

若 $R$ 满足超滤极限性质，将数据降到有限环 $R/(j!R)$，它们都是 Artinian。温和性及扭曲范数等式传到各商。逐商取满足等式和同余的可逆矩阵 $g_j$，对其各项及逆矩阵应用 $R$-代数同态 $\Lambda$。乘法保证保持可逆性，$R$-线性保持同余，交织性保证所得矩阵满足原扭曲等式。 [与作用交织的有限商回升映射](/proof/notes?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean#l84-istameatlevelexists_alghom_of_finite_quotients) · [Lean 源码 · 从有限商拼回原环](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=129#L120)

[Lean 源码](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=156#L120)

### L161 IsTameAtLevel.hilbert90_unit

给定单位 $x\equiv1\pmod m$，且 $\prod_{i<p}\sigma^i(x)=1$。将 $x$ 视为 $1\times1$ 可逆矩阵，用矩阵版本取得可逆矩阵 $k\equiv I\pmod m$ 及 $x\sigma(k)=k$。取行列式，得到单位 $g\equiv1\pmod m$ 且 $x\sigma(g)=g$。 [Lean 源码 · 把矩阵结果用于秩一并取行列式](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=163#L158)

## 同余单位群上的范数

### L170 IsTameAtLevel.exists_norm

先设 $R$ 有限。令 $H=\{z\in R^\times:z\equiv1\pmod m\}$，是被 $\sigma$ 保持的有限交换群。定义 $D(z)=z/\sigma(z)$ 及 $N(z)=\prod_{i<p}\sigma^i(z)$。有 $\ker D=H^\sigma$，周期乘积说明 $\operatorname{im}N\subset H^\sigma$。相邻项相消给 $N(D(z))=1$，单位 Hilbert 90 给反向包含，所以 $\ker N=\operatorname{im}D$。因此

$$
|\operatorname{im}N|
=\frac{|H|}{|\ker N|}
=\frac{|H|}{|\operatorname{im}D|}
=|\ker D|.
$$

由像的包含及基数相等，$\operatorname{im}N=H^\sigma$。对固定单位 $x\in H$，取 $z\in H$ 使 $N(z)=x$。其逆仍在 $H$，亦可直接由 $z^{-1}-1=-z^{-1}(z-1)$ 被 $m$ 整除看出。 [同余单位的 Hilbert 90](/proof/notes?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean#l161-istameatlevelhilbert90_unit) · [Lean 源码 · 同余单位群、核与像的有限指数](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=187#L178)

若 $R$ 满足超滤极限性质，在每个有限商中对 $x$ 的像应用有限环结论。经 $\Lambda$ 送回各商中选定的单位，得到原环的单位。因为 $\Lambda$ 是 $R$-代数同态且交织作用，它保持这两个同余及范数等式，结论成立。 [Lean 源码 · 用有限商与交织同态传回范数](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=177#L170)

[Lean 源码](/?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean&view=source&end=187#L170)
