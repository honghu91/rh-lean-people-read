# 平方零扩张与群概形的切坐标

### L21 exists_isAffineOpen_landsIn

取 $\operatorname{Spec}B$ 的闭点在 $X$ 中的像，并取包含它的仿射开邻域。局部环谱的每点都泛化闭点，故整个谱都映入此开集。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source&end=22#L21)

### L25 IsSqZeroExt

要求 $\psi$ 满射，且任意两个被 $\psi$ 杀掉的元素的乘积为零，亦即核的平方为零。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source&end=26#L25)

### L29 IsInfinitesimal

沿 $\operatorname{Spec}(\psi)$ 将 $y$ 拉到约化后的测试环。要求所得群值点是零截面。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source#L29)

### L33 tangentCoords

第 $i$ 个切坐标取正则截面 $z_i$ 在 $y$ 处的值减去它在同一底点上零截面处的值。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source#L33)

### L37 IsEtaleChart

任取平方零满射 $\psi:C\to D$ 及 $C$ 值底点 $t$。若 $D$ 值点 $x$ 落在 $V$，位于 $t$ 的约化上，且 $l_i\in C$ 在 $\psi$ 下给出 $z_i(x)$，就要求存在唯一位于 $t$ 上的 $C$ 值点，沿 $\psi$ 约化为 $x$，并在各 $z_i$ 上取值 $l_i$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source&end=39#L37)

### L42 sqZeroReduction

取平凡平方零扩张 $R\oplus M$ 到 $R$ 的第一投影，并取其谱映射。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source#L42)

### L44 isSqZeroExt_fstHom

第一投影满射，因为 $r$ 可由 $(r,0)$ 提升。核中的元素都是 $(0,m)$，用平凡平方零扩张的乘法，任意两个这样的元素相乘为零。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source#L44)

### L48 IsLieChart

先要求 $V,z$ 是结构态射的 étale 坐标图。对每个由 $s$ 经环映射 $\phi$ 得到的底点 $t$，要求零点落在 $V$。对所有平方零扩张及其中约化为零的点，要求切坐标将标量 $a$ 的作用变为基变换后的矩阵 $m(a)$ 的乘法，并将两无穷小点相加变为坐标向量相加。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source&end=52#L48)

### L56 HasSignature

要求存在向量 $X,\xi$ 及指标 $k$，使 $X_k$ 为单位，各 $m(a)$ 都以 $\rho(a)$ 为 $X$ 的特征标量，且 $m(b)-\rho(b')I=X\xi^{\mathsf T}$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source&end=57#L56)

### L62 IsSqZeroExt.surjective

满射 $\psi$ 给出模其核的商，且核平方为零，因此包含于所有素理想。商谱与原谱同胚，特别是 $\operatorname{Spec}(\psi)$ 满射。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source&end=64#L62)

### L66 IsSqZeroExt.landsIn_of_comp

每个源谱的点都有一个在 $\operatorname{Spec}(\psi)$ 下的原像。若复合点落在 $V$，从原像代入即可见原点也落在 $V$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source&end=67#L66)

### L72 exists_isEtaleChart

在 $x$ 处由相对维数 $d$ 的光滑性取仿射开集 $V$、底中的仿射开集 $U$，及一个在 $d$ 个变量的多项式环上 étale 的图环表示 $g:\Gamma(U)[X_i]\to\Gamma(V)$。取 $z_i=g(X_i)$。给定坐标提升问题，平方零谱映射满射，故约化落在 $U$ 的底点 $t$ 也落在 $U$。它与现有点在仿射图上分别给 $\sigma:\Gamma(U)\to C$ 及 $\xi:\Gamma(V)\to D$。

指定基底 $\sigma$ 与坐标 $l_i$ 等价于指定多项式环对 $C$ 的作用，即系数由 $\sigma$ 映射、变量映到 $l_i$。相容条件保证 $\xi$ 与模 $\psi$ 的这套作用相容。$g$ 形式光滑且 $\psi$ 满射、核平方为零，故 $\xi$ 提升成多项式环上的代数映射 $\rho:\Gamma(V)\to C$，从而给出所需点。任一其他提升也落在 $V$，因为其约化落在 $V$，且具有同一多项式环作用。由形式非分歧性，两提升相同。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source&end=89#L72)

### L91 tangentCoords_zero

零点的每个切坐标是同一截面值减去自身，故向量为零。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source#L91)

### L96 HasSignature.of_points

假设环映射 $\sigma_n$ 的联合核为零，且每次特化后都有给定签名。令 $q=m(b)-\rho(b')I$。对每个 $\sigma_n$，有 $\sigma_n(q)=X\xi^{\mathsf T}$，且 $m(b)$ 的特征方程给出 $\sigma_n(q)X=\sigma_n(\rho(b)-\rho(b'))X$。另一方面外积乘 $X$ 等于 $\operatorname{tr}(\sigma_n(q))X$。在 $X$ 的单位坐标处约去，得到迹等式。在同一特化中，$q$ 的各列都满足各个 $m(a)$ 的特征方程，所有二阶子式均为零。由联合核为零，迹、列及子式等式都在 $B$ 中成立。

设 $C$ 为局部环，且 $\phi(\rho(b)-\rho(b'))$ 是单位。由迹等式，$\phi(q)$ 的迹是单位，故有一个单位对角元 $u=\phi(q_{kk})$。取 $X$ 为第 $k$ 列、$\xi^{\mathsf T}$ 为第 $k$ 行除以 $u$，于是 $X_k=u$。列方程给出特征条件，经过 $\phi$ 的二阶子式等式给出 $\phi(q_{ij})=X_i\xi_j$，得到要求的签名。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source&end=108#L96)

### L114 IsInfinitesimal.smul

约化与标量作用相容，因而 $y$ 约化为零时，$c y$ 约化为 $c0=0$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source#L114)

### L120 IsInfinitesimal.precomp

环映射的等式 $\chi\phi=\psi\kappa$ 给出谱映射上的交换方块。约化 $a\gg y$ 等于先沿 $\psi$ 约化 $y$ 再作 $\kappa$ 的基变换，后者拉回的是零点。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source&end=121#L120)

### L128 IsEtaleChart.existsUnique_tangentCoords_eq

用 étale 图的唯一提升性质，约化点取零点在 $D$ 上的拉回。在 $C$ 上要求 $z_k$ 的值为 $z_k(0)+l_k$，这因 $\psi(l_k)=0$ 及截面求值的自然性而提升正确的 $D$ 值。把所求点的两个条件分别写为约化为零及坐标差为 $l$，得到存在且唯一。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source&end=131#L128)

### L134 IsEtaleChart.tangentCoords_comp

由于 $y$ 的约化为零且平方零谱映射满射，$y$ 自身落在含零点的图 $V$，其沿 $a$ 的拉回亦然。正则截面值沿 $a$ 由 $\chi$ 映射，而零点也由零点拉回。分别对两项使用求值自然性，再用 $\chi$ 保持减法。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source&end=136#L134)

### L138 IsEtaleChart.map_tangentCoords_eq_zero

在 tangentCoords_comp 中取由 $\psi$ 给出的约化映射。由无穷小假设，所得点为零，故各坐标的 $\psi$ 像等于零点的切坐标，即 $0$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source&end=139#L138)

### L141 IsEtaleChart.eq_zero_of_tangentCoords

在 existsUnique_tangentCoords_eq 中取全零坐标向量。$y$ 和零点具有同一约化及切坐标，由唯一性相等。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source&end=142#L141)

### L148 exists_isLieChart

在 $s$ 上的零截面的闭点处取 étale 坐标 $z$ 及其开图 $V$。因为 $B$ 局部，零截面从整个 $\operatorname{Spec}B$ 映入 $V$，所以每次基变换的零点也落在 $V$。

在平凡平方零扩张 $B\oplus B^{2g}$ 上构造两无穷小点 $Y_1,Y_2$。由 existsUnique_tangentCoords_eq，可使其 $g$ 个坐标分别为前半、后半的标准基向量。对任意 $c\in O$，$c(Y_1+Y_2)$ 的切坐标仍在平方零核中。取其每一坐标在 $B^{2g}$ 的系数，组成一组线性形式。

给定任意 $B\to C$ 及 $\psi:C\to C'$ 上的两无穷小点 $y_1,y_2$，tangentCoords_comp 和 map_tangentCoords_eq_zero 给出与基变换相容且属于 $\ker\psi$ 的两组切坐标。送 $B^{2g}$ 的标准基到它们，因核平方为零而给出一个 $B$-代数映射 $B\oplus B^{2g}\to C$。拉回的 $Y_1,Y_2$ 约化为零且有指定坐标，由唯一性即为 $y_1,y_2$。于是 $c(y_1+y_2)$ 的切坐标由上述线性形式在这两组坐标上求值。

取 $y_2=0$，前半系数就是 $m(c)$ 的每一行，给出标量作用式。取 $c=1$，将线性形式按两组坐标拆开，给出加法式。该构造适用于任意 $B\to C$ 及其进一步基变换，满足 IsLieChart 的全部条件。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source&end=173#L148)

### L178 IsInfinitesimal.nsmul_injective_and_eq_zero

沿 $a$ 把 exists_isLieChart 的图拉到 $C$。由图中的加法性对 $m$ 归纳，$my$ 仍为无穷小点且其切坐标为 $(m:C)\,dz(y)$。若 $(m:C)$ 是单位且 $my=0$，则约去该单位得 $dz(y)=0$，用 eq_zero_of_tangentCoords 得 $y=0$。若 $(m:C)=0$，则 $dz(my)=0$，同一判据给出 $my=0$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source&end=185#L178)
