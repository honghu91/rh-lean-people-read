# Cartier 引理、同源核与挠点约化参数

### L25 cartier

设 $K$ 是包含 $V$ 的特征零代数闭域，$S$ 在 $V$ 上有限平坦。假设其谱是交换群概形的子对象，且对将第一、第三点相加再减去第二点的三元运算封闭。将 $S$ 扩标量到 $R=K\otimes_V S$。平坦性与 $V\hookrightarrow K$ 使 $S\to R$ 单射。因而给定非零元的像 $s$ 非零，零化理想 $\operatorname{Ann}(s)$ 是真理想。由 nullstellensatz_exists_le_ker，取 $K$ 点 $c:R\to K$，满足 $\operatorname{Ann}(s)\subseteq\ker c$。 [从真理想到代数闭域上的点](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FZpowSum.lean#l84-nullstellensatz_exists_le_ker)

证明过 $c$ 的切向量都为零。设 $v:R\to K[\epsilon]$ 模 $\epsilon$ 为 $c$。在 $R[\epsilon]$ 上，将恒等的常项点减去常值 $c$ 再加上 $v$ 的标量扩张。由三元封闭条件，此点给出 $\rho:R\to R[\epsilon]$。将其模 $\epsilon$ 后，三元运算中的常值 $c$ 抵消，故 $\rho$ 提升恒等。对其基系数施加 $c$ 后，前两项抵消，故得到 $v$。这两次识别用到了原嵌入的单态性。写 $\rho(f)=f+\epsilon D(f)$，由乘法相容，$D$ 是导子。

任取 $f\in R$，写 $g=f-c(f)$。由于 $R$ 是有限维的 Artin 环，存在 $n,y$ 使 $g^n=g^{n+1}y$。对每个 $n$ 归纳证明，若 $t g^n=0$，则 $c(t Dg)=0$。$n=0$ 时 $t=0$。若 $t g^{n+1}=0$，施加导子并乘以 $t$，得到 $(n+1)t^2 Dg\cdot g^n=0$。归纳给出 $(n+1)c(tDg)^2=0$。域 $K$ 特征零，故 $c(tDg)=0$。取 $t=1-gy$，它的 $c$ 值为 $1$，于是 $v(f)$ 的无穷小分量 $c(Dg)$ 为零。

对 $c$ 和零理想应用 exists_mem_colon_of_tangent，得到 $b\in R$，使 $b\ker c=0$ 且 $c(b)\ne0$。若 $c(s)=0$，则 $bs=0$，从而 $b\in\operatorname{Ann}(s)\subseteq\ker c$，矛盾。因此 $c(s)\ne0$，将 $c$ 限制回 $S$ 即得所求映射。 [切点判据给出的理想商元素](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FTangentNakayama.lean#l10-exists_mem_colon_of_tangent) · [Lean 源码](/?file=src%2FLib%2FShimura%2FCongruenceRelation%2FKernelReduction.lean&view=source&end=42#L25)

### L47 ker_factors_of_points

由 exists_finite_kernel_ring，把 $\ker\psi$ 表为有限平坦的 $\operatorname{Spec}S$。其 $\mathbb C$ 点群有限，所以每个点都具有有限加法阶数。将闭浸入 $j$ 沿核到 $Y$ 的映射拉回，得到 $S$ 中的因子分解理想。题设保证核的每个 $\mathbb C$ 点杀掉该理想。核在三元运算 $x-y+z$ 下封闭，L25 表明若理想有非零元，则某个 $\mathbb C$ 点能探测到它。故理想为零，整个核经过 $j$ 因子分解。任意 $z$ 先经过核，再用此因子分解。 [有限平坦核的坐标环](/proof/notes?file=src%2FLib%2FShimura%2FAbelianScheme%2FKernelRing.lean#l155-exists_finite_kernel_ring) · [Lean 源码](/?file=src%2FLib%2FShimura%2FCongruenceRelation%2FKernelReduction.lean&view=source&end=54#L47)

### L59 isGoodAt_ker_spec

记 $\mathfrak w=\ker\rho$。展开 PEL.IsGoodAt，得到素数 $p$ 落在 $\mathfrak w$，以及 $b$ 和所要求的两个互素关系。域 $k$ 中 $p$ 的像为零，故 ringChar_of_prime_eq_zero 给出 $\operatorname{char}k=p$。另一方面 $p$ 在 $\mathcal O_E$ 中非零，故 $\mathfrak w\ne0$。在 Dedekind 环中对 $\mathfrak w^2\subseteq\mathfrak w$ 用 exists_sup_span_eq，选 $c$ 使 $\mathfrak w^2+(c)=\mathfrak w$。因此 $\rho(c)=0$，且 $\mathfrak w^2\ne\mathfrak w$ 给出 $c\ne0$。用有限生成模的 exists_sub_one_mem_and_smul_le_of_fg_of_le_sup，得到 $t\equiv1\bmod\mathfrak w$ 且 $t\mathfrak w\subseteq(c)$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FCongruenceRelation%2FKernelReduction.lean&view=source&end=67#L59)

### L77 placeTorsion

取 $C$ 点的 $\mathcal O_E$ 模中被 $\ker(x.\mathrm{baseHom})$ 的每个元素杀掉的子模，定义为 placeTorsion。 [Lean 源码](/?file=src%2FLib%2FShimura%2FCongruenceRelation%2FKernelReduction.lean&view=source&end=78#L77)

### L82 placeTorsionMap

沿 $G:C\to C'$ 对应的谱映射拉回点。拉回与加法及 $\mathcal O_E$ 的作用相容，所以继续被同一理想杀掉，并给出所需线性映射。 [Lean 源码](/?file=src%2FLib%2FShimura%2FCongruenceRelation%2FKernelReduction.lean&view=source&end=83#L82)

### L85 placeTorsionMap_comp

沿复合环映射拉回等于依次沿两映射拉回，这是 map_comp_assoc。底层点相等后，子模中的元素由 Subtype.ext 相等。 [Lean 源码](/?file=src%2FLib%2FShimura%2FCongruenceRelation%2FKernelReduction.lean&view=source&end=87#L85)

### L92 ker_factors_of_torsionPoint

将 $y$ 基变换到 $\mathbb C$。全结构的挠点在泛点仍单射，因为截面沿泛点的限制由 bijective_restrict_genericPt 单射。用 exists_apply_eq_of_torsion，泛点的每个有限阶点来自全结构的一条挠截面。若该点在 $\psi$ 的核内，分离性使其挠截面的像在 $V$ 上也为零。题设给出这条截面经过 $j$ 的因子分解，限制到泛点即满足 L47。对同源 $\psi$ 用其有限平坦性，应用 L47。 [截面到泛点截面的双射](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FHolomorphicFamily.lean#l40-bijective_restrict_genericpt) · [Lean 源码](/?file=src%2FLib%2FShimura%2FCongruenceRelation%2FKernelReduction.lean&view=source&end=101#L92)

### L112 exists_lie_line

取给出签名的 Lie 图表。将 $k[\epsilon]$ 点经群基变换等价识别于特殊纤维的点。约化为零恰是无穷小，相应的图表坐标在 $\epsilon k$ 内。记签名的特征向量为 $Y$、秩一矩阵的行向量为 $\xi$。用 existsUnique_tangentCoords_eq，对每个 $a\in k$ 定义 $Z(a)$ 为坐标 $Y_j\epsilon a$ 对应的唯一无穷小点。图表的加法恒等式使 $Z$ 可加。有一个 $Y_j$ 为单位，故 $Z(1)\ne0$。

签名的矩阵恒等式 $m(c)Y=\rho(c)Y$ 结合图表的作用等式，给出 $c\cdot Z(a)=Z(\rho(c)a)$。将 $Z(1)$ 沿 $\epsilon\mapsto a\epsilon$ 拉回，坐标也变成 $Y_j\epsilon a$，故由唯一性得到 $Z(a)$。最后 $\rho(\beta-b)=0$，而签名把 $\bar\beta-b$ 的切作用写为 $Y\xi^{\mathsf T}$。对任意约化为零的 $v$，其坐标为 $\epsilon v_j$，所以 $(\bar\beta-b)v$ 的坐标是 $Y_j\epsilon\sum_i\xi_i v_i$，也就是某个 $Z(a)$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FCongruenceRelation%2FKernelReduction.lean&view=source&end=136#L112)

### L147 exists_ker_parameter

写 $d=\beta-b$、$d'=\bar\beta-b$。它们互素且互为共轭，故 $d\ne0$。乘 $d^{M+1}$ 有限平坦，其核由闭子概形 $\operatorname{Spec}S$ 表示，记嵌入为 $\iota$。题设中的 $z$ 由 $\gamma:S\to B$ 表示，记 $o=\pi\gamma:S\to k$。令 $p_o$ 为 $o$ 的常项提升点。由 L112，切向量 $Z(1)$ 被 $d$ 杀掉，故 $Z(1)+p_o$ 仍在该核，给出一点 $v_0:S\to k[\epsilon]$。它提升 $o$ 且其无穷小部分非零。取一个 $T\in S$，使 $v_0(T)$ 的无穷小分量非零，设 $\tau=o(T)-\gamma(T)$，于是 $\pi(\tau)=0$。此选择只用到 $z,\pi$。

现固定题设的 $\psi,c,G$。每条挠截面 $c_j$ 被 $d$ 杀掉，在 $\operatorname{Spec}S$ 中给出映射 $\lambda_j:S\to V$。这些映射互异，因为全结构的挠点映射单射。它们构成有限集，因为限制到分式域 $\mathbb C$ 后仍互异，有限核的泛点有限。写 $\chi=G\gamma$，并在第一项经结构映射进入坐标环后，置 $\delta_j(a)=\lambda_j(a)-a\in S$。若 $c_j$ 约化到 $o$，则 $\chi(\delta_j(T))=G(\tau)$。若约化不同，选 $a_j$ 使 $\pi\gamma(\delta_j(a_j))\ne0$，于是 $\gamma(\delta_j(a_j))$ 在局部环 $B$ 中为单位。记约化到 $o$ 的指标数为 $r$。

对第一个蕴涵，取上述各个 $a_j$，对约化到 $o$ 的指标取 $a_j=T$。在核的仿射概形中用 $\prod_j\delta_j(a_j)$ 切出闭子概形，并经 $\iota$ 视作原群概形的闭子概形。乘 $\upsilon$ 把每个 $\psi$ 核中的全结构挠截面送到某个 $c_j$，所以把它送入此闭子概形。L92 将这个因子分解推广到 $\psi$ 核的任意点。对 $a^*u$ 应用，因 $\upsilon u=z$，得到 $\chi(\prod_j\delta_j(a_j))=0$。每个 $\chi(\delta_j(a_j))$ 整除其对应的 $G(\tau)$ 或 $1$，于是 $0$ 整除 $G(\tau)^r$，故该幂为零。

对第二个蕴涵，设所有 $c_j$ 均在 $\psi$ 的核中。令 $J$ 为 $\psi$ 核在 $\operatorname{Spec}S$ 上切出的理想。每个 $\lambda_j$ 杀掉 $J$。以下证明任意被约化到 $o$ 的全部 $\lambda_j$ 杀掉的元素 $a_0\in S$，其 $\chi(a_0)$ 被 $G(\tau)^r$ 整除。

固定一个约化到 $o$ 的 $j$。过 $o$ 的任意切点 $v:S\to k[\epsilon]$ 的差点 $\iota(v)-p_o$ 是被 $d^{M+1}$ 杀掉的无穷小点。由 $d^{M+1}$ 与 $d'$ 的 Bézout 关系，可将差点写成 $d'$ 倍的无穷小点。L112 表明它在 $Z$ 的像中，故 $v$ 的无穷小部分是 $v_0$ 的无穷小部分的一个标量倍。如果 $v$ 还杀掉 $\delta_j(T)$，那么它在 $T$ 的无穷小分量为零，此标量必为零。对截面 $\lambda_j$ 和理想 $(\delta_j(T))$ 应用 exists_mem_colon_of_tangent，得到 $b_j$，满足 $o(b_j)\ne0$ 且 $b_j\ker\lambda_j\subseteq(\delta_j(T))$。 [切点消失推出理想商包含](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FTangentNakayama.lean#l10-exists_mem_colon_of_tangent)

对约化到 $o$ 的指标集归纳。加入 $j$ 时，由上述包含写 $b_ja_0=\delta_j(T)a_1$。对其余同纤维的 $i$，$\lambda_i(\delta_j(T))\ne0$。否则将 $b_j\delta_j(a)\in(\delta_j(T))$ 对任意 $a$ 施加 $\lambda_i$，因为 $\lambda_i(b_j)$ 的约化 $o(b_j)$ 非零，消去它便得 $\lambda_i(a)=\lambda_j(a)$，矛盾。于是施加 $\lambda_i$ 到 $b_ja_0=\delta_j(T)a_1$ 并消去非零因子，知 $a_1$ 仍被余下的 $\lambda_i$ 杀掉。归纳给出相应次数的整除性。再用 $\chi(b_j)$ 是单位及 $\chi(\delta_j(T))=G(\tau)$，补上一个幂，得到完整整除性。对 $a_0\in J$ 应用它。若 $G(\tau)^r=0$，则 $\chi$ 杀掉 $J$，即拉回后的 $z$ 在 $\psi$ 的核中。 [Lean 源码](/?file=src%2FLib%2FShimura%2FCongruenceRelation%2FKernelReduction.lean&view=source&end=200#L147)

### L207 exists_param_pow_card_eq_zero

由 L59 取 $\mathfrak w,c,t,b$，其中 $c\in\mathfrak w$ 非零，$t\equiv1\bmod\mathfrak w$、$t\mathfrak w\subseteq(c)$，且 $d=\beta-b\in\mathfrak w$ 与 $\bar\beta-b$ 互素。定义 $\nu$ 为将全结构的 $\mathfrak w$ 挠截面约化再沿群基变换等价送到 $A_x[\mathfrak w](k)$。线性相容性说明它可加。

先证每个 $z$ 的参数结论。将 $z$ 视作 $y$ 的点，在 L147 用 $M=1$，并取全部 $\mathfrak w$ 挠截面作所需的单射族。对第一个蕴涵取 $\psi=[c]$、$\upsilon=t$ 和 $u=z$。因为 $t-1\in\mathfrak w$，$tz=z$。若全结构中的挠元 $s$ 在 $[c]$ 核中，则由结构的单射性有 $cs=0$，而 $t\mathfrak w\subseteq(c)$ 蕴含 $ts$ 是 $\mathfrak w$ 挠。又 $cz=0$。因此参数的幂为零，指数正是 $\#\nu^{-1}(\pi z)$。若 $\pi z=0$，在 L147 的第二个蕴涵取恒等同源和仅含零截面的单点族，指数为 $1$。每当 $G(\tau)=0$，便有 $Gz=0$。

最后若 $\nu$ 的零纤维只有零，取 L112 给出的非零切点 $Z(1)$ 于 $B=k[\epsilon]$ 上。它约化为零，且 $\mathcal O_E$ 通过 $\rho$ 作用在此直线上，故它是 $\mathfrak w$ 挠点。刚证的幂关系在此指数为 $1$，所以 $\tau=0$。取 $G$ 为恒等，由参数的第二个性质推出 $Z(1)=0$，矛盾。因此存在约化为零的非零全结构挠元。 [Lean 源码](/?file=src%2FLib%2FShimura%2FCongruenceRelation%2FKernelReduction.lean&view=source&end=226#L207)
