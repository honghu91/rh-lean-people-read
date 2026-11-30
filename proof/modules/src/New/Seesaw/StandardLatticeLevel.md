# 标准格的弦赋值与列层的整嵌入

## 来自分级格基的两个结论

### L16 Grading.hasNearLines_zero

设 $Y$ 的有限框架与分级格基 $L$ 生成同一格，弦行的尺度是 $(a/\bar a)^n$。设层 $K\subseteq K_f$，且某个有限 Bessel 元左乘 $x$ 后落入 $K$。取该元的逆为 $r$，则 $r^{-1}x\in K_f$。令 $R$ 为 $r$ 在有理坐标中的矩阵，取 $b=RL$。因为 $L$ 与 $V.x_{\!f}$ 只差右乘一个整可逆矩阵，且 $r^{-1}x\in K_f$，所以 $b^{-1}V.x_{\!f}x$ 整可逆。因此 $b$ 是 $x$ 所给格的一个基。 [Lean 源码 · 以 Bessel 元移动分级格基](/?file=src%2FNew%2FSeesaw%2FStandardLatticeLevel.lean&view=source&end=23#L16)

$R$ 是对分级排序的分块三角矩阵，并在所有弦对角元取值 $1$。分级格基 $L$ 也是分块三角的。故 $b$ 的弦对角元等于 $L$ 的相应对角元。它在奇长弦上是 $(a/\bar a)^n$，在偶长弦的前半乘以 $a^{-1}$，后半乘以 $\bar a$。这些恰是比较基准，因此逐位点的对数赋值变化为 $0$，即 $\operatorname{HasNearLines}$ 的零误差情形。 [引用引理 · Bessel 群在有理坐标中的三角性和弦对角元](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FFiniteBesselGroup.lean#l96-gradingmem_besselgroup_iff "从这组定义或引理的第一条中文小节开始") · [分级格基的各块](/proof/notes?file=src%2FNew%2FSeesaw%2FLatticeAndTorsionDefs.lean#l16-gradedlatticebasis) · [Lean 源码 · 比较 $b$ 与基准的弦赋值](/?file=src%2FNew%2FSeesaw%2FStandardLatticeLevel.lean&view=source&end=23#L19)

### L25 Grading.inclXFin_mem_Kf

设 $h$ 在标准 $X$ 上整酉，且其末行与单位矩阵的末行模 $\pi$ 同余，其中 $\pi$ 满足分裂平方自由层条件。令 $r=\operatorname{inclXFin}(h)$。在有理坐标中，$r$ 的矩阵 $R$ 在 $X$ 上作用为 $h$，在弦上为单位。令 $F$ 是 $V$ 的有限框架矩阵，$J$ 是有理 Gram 矩阵。由 $F^*JF=1$，有 $F^{-1}=F^*J$。又 $J$ 在 $X$ 块为单位，且 $R-1$ 只支撑在这个块，所以

$$
F^{-1}(R-1)F=F^*(R-1)F.
$$

用 $F=L k$ 表示与分级格基 $L$ 的整换基，其中 $k$ 整可逆。若 $D_X$ 是 $L$ 在 $X$ 行列上的块，右侧就是 $D_X^*(h-1)D_X$ 嵌入整个矩阵后，再从左右乘 $k^*,k$。所以只需验证这个 $X$ 块整。 [Lean 源码 · 把嵌入矩阵减单位后改写到分级格基](/?file=src%2FNew%2FSeesaw%2FStandardLatticeLevel.lean&view=source&end=33#L25)

偶长弦时 $D_X=1$，$h-1$ 已整。奇长弦时 $D_X$ 将末列乘 $\bar\pi^{-1}$，$D_X^*$ 将末行乘 $\pi^{-1}$。末行的 $\pi$ 整除性由假设给出。这一行的同余条件定义一个子群，故对 $h^{-1}$ 也成立。取共轭转置即得末列的 $\bar\pi$ 整除性。末对角元需同时除以 $\pi\bar\pi$。分裂条件保证每个有限处上 $\pi,\bar\pi$ 至少其中一个为单位，从而这一项也整。故 $r$ 的有限矩阵为 $1$ 加整矩阵。它是酉矩阵，其共轭转置即其逆，也整，因此 $r\in K_f$。 [分裂层上同时缩放末行和末列的整性](/proof/notes?file=src%2FNew%2FFilling%2FLatticeChart.lean#l49-isintmatrix_scaleat_sub_one) · [Lean 源码 · 分弦长奇偶并恢复整酉层条件](/?file=src%2FNew%2FSeesaw%2FStandardLatticeLevel.lean&view=source&end=33#L25)
