# Borel 半不变式与 Fischer 配对

把变量矩阵按行的颜色分块。每块独立右乘一个上三角矩阵。半不变多项式的变换因子由各块的对角权给出。Fischer 配对把多项式当作常系数微分算子，便于比较行代换与其转置的作用。

### L22 mem_nabla

记 $b_\tau$ 为各颜色的一般上三角矩阵。半不变式定义为通用多项式恒等式

$$
f(Yb)=\left(\prod_{\tau,i}(b_\tau)_{ii}^{l_{\tau,i}}\right)f(Y).
$$

若通用恒等式成立，将矩阵及三角变量代入任意交换 $R$ 代数，就得到所有具体值的等式。反过来，在具体值的条件中选通用多项式环及其变量，便恢复定义等式。 [Lean 源码 · 在通用多项式恒等式与任意代入之间转换](/?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean&view=source&end=24#L19)

### L26 半不变模的分次乘法结构

常数 $1$ 的权是零。若 $f$、$g$ 分别具有权 $l,l'$，则变换 $fg$ 时两个对角字符相乘，指数相加。因此 $fg$ 具有权 $l+l'$，给出按权分次的乘法。 [Lean 源码 · 用代入判据检查单位及乘积](/?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean&view=source&end=27#L26)

### L31 minor_mem_nabla

设 $I$ 的 $h$ 个所选行同属颜色 $\tau$。上三角变换后，前 $h$ 个列坐标只依赖原前 $h$ 个坐标。于是子式的矩阵右乘 $b_\tau$ 的前 $h$ 阶上三角块。取行列式，系数为该块对角元之积，所以权在颜色 $\tau$ 的前 $h$ 个指标上各为 $1$。 [Lean 源码 · 将变换后的子式写成方阵乘积并取行列式](/?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean&view=source&end=35#L29)

### L38 rowSubst_mem_nabla

行代换在每种颜色内作左乘 $Z_\tau$。它和同色上三角矩阵的右乘交换，因为 $Z_\tau(Y_\tau b_\tau)=(Z_\tau Y_\tau)b_\tau$。将这个等式代入 $f$ 的半不变式，得到相同的对角权。因此行代换保持半不变权。 [Lean 源码 · 在每个颜色块交换行代换与上三角列变换](/?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean&view=source&end=39#L37)

### L41 rowSubst_rowSubst

先把 $f$ 写成 $f(Z'Y)$，再在该多项式中置 $Y=ZY_0$，得到 $f((Z'Z)Y_0)$。所以两次代换等于按位点用矩阵乘积代换。 [Lean 源码 · 展开复合代换并交换有限的矩阵求和](/?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean&view=source&end=42#L41)

### L44 rowSubst_one

用单位矩阵代换时，每个矩阵变量保持原值，因此所有多项式都保持。 [Lean 源码 · 将单位矩阵代换化为恒等](/?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean&view=source#L44)

### L46 fockPairing_comm

对 $p=\sum_\alpha p_\alpha X^\alpha$、$q=\sum_\alpha q_\alpha X^\alpha$，Fischer 配对为 $\sum_\alpha\alpha!\,p_\alpha q_\alpha$，其中 $\alpha!$ 是各指数阶乘的积。因为底环交换，各项可交换 $p_\alpha,q_\alpha$，故配对对称。 [Lean 源码 · 比较两种顺序的单项式系数和](/?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean&view=source&end=47#L46)

### L49 map_jet

沿 $p$ 对形式级数 $F$ 取 jet，是对 $p$ 中有限多个指数求 $\alpha!\,p_\alpha F_\alpha$ 的和。环同态保持有限和、系数乘积和阶乘整数，因此先取 jet 再映射，等于同时映射 $p,F$ 后取 jet。 [Lean 源码 · 对多项式的加法和单项式验证基变换](/?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean&view=source#L49)

### L51 map_fockPairing

将 $q$ 视为形式幂级数后，Fischer 配对就是对它沿 $p$ 取 jet。该包含与系数映射相容，因此直接应用 L49。 [Lean 源码 · 将配对的基变换归约到 jet](/?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean&view=source#L51)

### L56 fockPairing_rowSubst

写配对为 $\langle p,q\rangle=p(\partial)q(0)$。行代换 $Z$ 将 $p$ 的每个行变量替换成对应的矩阵线性组合。在微分算子一侧，这就将相应偏导替换成同一线性组合。

在 $q(Z^{\mathsf T}Y)$ 一侧，对变量 $Y_i$ 的形式偏导由链式法则给出

$$
\partial_{Y_i}q(Z^{\mathsf T}Y)
=\sum_a Z_{ia}\,(\partial_a q)(Z^{\mathsf T}Y),
$$

这里对每个颜色与列分别应用同一式。对多项式 $p$ 的每个因子重复这一步，然后在零点评价。因为代换将零送到零，得到

$$
\langle p(ZY),q(Y)\rangle
=\langle p(Y),q(Z^{\mathsf T}Y)\rangle.
$$

[Lean 源码 · 对形式偏导证明链式法则并沿多项式结构归纳](/?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean&view=source&end=61#L53)

### L67 fockPairing_star_self_pos

配对 $\langle\bar p,p\rangle$ 的每项为 $\alpha!\,\overline{p_\alpha}p_\alpha$。星序保证各项非负，在整环中对非零系数严格为正。正整数阶乘在此有序系数环中为正。非零多项式至少有一个非零系数，故整个有限和严格为正。 [Lean 源码 · 展开 Fischer 和，对非零系数使用星序的正性](/?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean&view=source&end=71#L65)

### L75 diagramWeight_apply

图形权在 $(\tau,i)$ 的贡献来自位点 $\tau$、高度 $h$ 且 $i<h<N_\tau$ 的列。这些列各贡献 $1$，合计为 $\sum_{i<h<N_\tau}\kappa_\tau(h)$。 [Lean 源码 · 在指定权坐标展开并合并求和](/?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean&view=source&end=76#L73)

### L80 diagramWeight_add

将列数从 $\kappa,\kappa'$ 合并为 $\kappa+\kappa'$。每个坐标上的求和按加法分配，所以得到两个图形权之和。 [Lean 源码 · 逐坐标交换列数相加与权求和](/?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean&view=source&end=81#L78)

### L83 map_nablaBasis

每个基元是由变量子式组成的有限积。环同态保持变量多项式及子式中的整数符号和乘加，所以映射基元等于在目标环中用同一填表构造基元。 [Lean 源码 · 将系数同态逐项移过基子式乘积](/?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean&view=source#L83)

### L85 map_highestPoly

最高权多项式是指定主子式的幂的乘积。对行列式和整数指数的乘积逐项映射，仍用同一列高和幂指数，得到目标环的最高权多项式。 [Lean 源码 · 沿系数同态映射主子式的幂](/?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean&view=source#L85)

### L87 map_detPow

整块行列式幂是通用的整数系数多项式。沿环同态作用后，仍是同一组整块变量与指数决定的乘积。 [Lean 源码 · 移过整块行列式及各位点幂乘积](/?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean&view=source#L87)

### L89 detPow_zero

所有指数为零时，每个行列式因子都取零次幂，等于 $1$。因此总乘积为 $1$。 [Lean 源码 · 把零指数的所有因子化为单位](/?file=src%2FLib%2FGLn%2FSchurModule%2FNabla.lean&view=source#L89)
