# 局部域的幂指数、Tate 范数公式与循环类

### L28 cokerKerIndex_local_units

记 $O$ 为 $L$ 的赋值环，取一致化元 $\pi$，用 $|\cdot|_A$ 表示 $A$ 的乘法赋值。$L^\times\simeq O^\times\times\mathbb Z$，因为每个非零元素唯一写成一个单位乘 $\pi$ 的整数次幂。给定的同构把 $Y$ 认作这一乘法群。对 $l$ 倍映射，`cokerKerIndex_mul_of_exact` 将所求比值化为 $O^\times$ 和 $\mathbb Z$ 上的比值之积，后者为 $l$。下面先验证单位群上的比值非零并计算它。

取 $V=1+l\pi O$。由于 $O$ 是离散赋值环且剩余域有限，非零理想 $(l\pi)$ 的商有限。$V$ 是单位模 $(l\pi)$ 约化的核，故其包含到 $O^\times$ 的映射有有限核和余核。由 `cokerKerIndex_natCast_eq_of_ne_zero`，可在 $V$ 上计算同一比值。记 $w=|l\pi|_A<|l|_A$。若 $a\in V$ 且 $a^l=1$，则 $|a-1|_A\le w$，由 `eq_of_pow_eq_one_of_val_sub_lt` 得 $a=1$。

映射 $d:V\to O/lO$ 将 $a$ 送到 $(a-1)/(l\pi)$ 的剩余类。若 $a=1+l\pi x,\ b=1+l\pi y$，则 $(ab-1)/(l\pi)=x+y+l\pi xy$，所以 $d$ 是群同态。取 $1+l\pi x$ 便得剩余类 $x$，故 $d$ 满射。目标被 $l$ 杀掉，故 $V^l\subseteq\ker d$。若 $d(a)=0$，则 $|a-1|_A\le |l|_A w$，需找到 $|z-1|_A\le w$ 的 $l$ 次根。$a=1$ 时取 $z=1$。否则取 $F(T)=a-T^l$，它在局部 Galois 结构给出的 $\Omega$ 中分裂。若每根 $z_j$ 都满足 $|1-z_j|_A>w$，对数导数公式给
$$
\left|\frac{F'(1)}{F(1)}\right|_A
=\left|\sum_j\frac{1}{1-z_j}\right|_A<w^{-1},
$$
但左边等于 $|l|_A/|a-1|_A\ge w^{-1}$，矛盾。故有一根 $z$ 满足所需界。此根的赋值为 $1$。每个 $g\in\Gamma$ 保持赋值，所以 $|g(z)/z-1|_A\le w$，且 $g(z)/z$ 是 $l$ 次单位根。再次用单位根引理得 $g(z)=z$。由固定域条件得 $z\in L$，再由界 $|z-1|_A\le w$ 得 $z\in V$。于是 $\ker d=V^l$。

因此 $V$ 的 $l$ 次幂映射核平凡，余核同构于有限群 $O/lO$。所得比值是正整数 $|O/lO|$。乘上 $\mathbb Z$ 因子的比值 $l$，得到非零比值 $l\,|O/lO|$。 [单位根引理](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean#l34-eq_of_pow_eq_one_of_val_sub_lt) [指数引理](/proof/notes?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean#l35-cokerkerindex_mul_of_exact "从这组定义或引理的第一条中文小节开始") [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCyclicNorm.lean&view=source&end=75#L28)

### L79 tate_index_formula_norm

Galois 群阶为素数 $l$，故取生成元 $\sigma$。稳定性使 $\sigma$ 作用于 $U$，且 $\sigma^l=1$。设 $j:V\hookrightarrow U$ 为包含，$N:U\to V$ 为范数。每个 $u\in U$ 的范数是其各共轭的乘积，仍在 $U$ 且在 $K^\times$，所以确实落在 $V$。$j$ 单射。被 $\sigma$ 固定就被全群固定，故 $\ker(\sigma-1)=j(V)$，其中 $\sigma-1$ 在加法记号下表示 $u\mapsto \sigma(u)/u$。

范数在 Galois 共轭下不变，故 $(\sigma-1)U\subseteq\ker N$。若 $y\in\ker N$，由 Hilbert 90 的 `exists_div_of_norm_eq_one`，可写 $y=z/\sigma(z)$。因此 $z$ 在 $L^\times/U$ 中的类被 $\sigma$ 固定，进而被全群固定。用题设条件取 $x\in K^\times$ 使 $w=x/z\in U$。则 $\sigma(w)/w=z/\sigma(z)=y$，故 $\ker N=(\sigma-1)U$。又 $N(j(x))=x^l$。这给出 `Tate.index_formula` 所需的两处正合性与 $Nj=l$，结合 $q_V\ne0$ 即得 $[V:NU]^{l-1}q_U=q_V^l$。 [`Tate.index_formula`](/proof/notes?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean#l107-tateindex_formula) [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCyclicNorm.lean&view=source&end=101#L79)

### L108 IsProGalois.of_fixingSubgroup_eq

经代数映射识别 $L$ 与其在 $\Omega$ 中的像。假设表明 $U$ 逐点固定该像，故其作用与 $L$ 的标量乘法相容。又由 Galois 对应，固定域 $\Omega^U$ 恰是该像，所以每个 $U$ 固定元素来自 $L$。$\Omega/L$ 的 Galois 性由塔式性质继承，作用的忠实性和各稳定子群的开放性也由原作用限制得到。结合闭子群 $U$ 的拓扑条件，得到所需的 `IsProGalois` 结构。 [闭子群的 Galois 结构](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FProfiniteGalois.lean#l39-%E7%B1%BB%E5%9E%8B%E7%B1%BB%E5%AE%9E%E4%BE%8B-l39) [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCyclicNorm.lean&view=source&end=112#L108)

### L122 QZChar.cyclicClass_spec

记 $U=\ker\chi$，$Q=\Gamma/U$ 有限，$M=\Omega^\times$ 用加法记号，$N$ 是 $Q$ 上的 $M$ 值函数模，作用为 $(gF)(q)=g(F(g^{-1}q))$。特征在 $Q$ 上诱导单射。记 $u(q)$ 为其在 $[0,1)$ 的代表，令 $c(p,q)=u(p)+u(q)-u(pq)$，即进位。取 $u(\gamma)$ 最大的陪集 $\gamma$。当 $q\ne1$ 时，$u(q)>0$ 且 $u(q\gamma)\le u(\gamma)$，所以 $u(q)+u(\gamma)$ 必发生进位。故 $c(q,\gamma)=1-\mathbf 1_{q=1}$。还由 $u$ 的表达式得
$$
c(p,qr)=c(p,q)-c(q,r)+c(pq,r).
$$
以下群元素出现在 $c$ 或 $Q$ 的计算中时，取其商中的像。令 $DF(q)=F(q\gamma)-F(q)$。$D$ 等变，消去常值函数，且 $\sum_q DF(q)=0$。$N$ 中每个连续一次余循环均为上边界，因为其 Shapiro 像由 Hilbert 90 是上边界，再用一次 Shapiro 注入性。

若 $x|_U=0$，取其代表二余循环 $z$。把 $z$ 视为取常值函数的余循环，二次 Shapiro 单射性给连续一上链 $a$ 使 $da=z$。因 $D$ 消去常值，$Da$ 是一次余循环，故 $Da(l)=l\varepsilon-\varepsilon$。取 $W=\sum_q\varepsilon(q)$。对该等式求和得 $lW=W$，因此 $W$ 来自 $K^\times$ 的单位。设 $s_g=\sum_q c(g,q)\varepsilon(q)$。以 $c(g,q)$ 对 $Da(l)$ 加权求和。左边换下标并用 $c(q,\gamma)=1-\mathbf 1_{q=1}$，得到 $a(l)(g^{-1}\gamma)-a(l)(\gamma)$，因为 $a(l)(q)$ 的系数为 $\mathbf 1_{q=g^{-1}\gamma}-\mathbf 1_{q=\gamma}$。右边在第一项沿 $q=lr$ 换下标，再用进位等式，得到 $l(c(g,l)W-s_l+s_{gl})-s_g$。将此差代入在 $\gamma$ 处求值的 $da(g,l)=z(g,l)$，得
$$
z(g,l)-c(g,l)W=(db)(g,l),\qquad b(g)=a(g)(\gamma)-g s_g .
$$
各函数空间取离散拓扑，所用作用、移位和有限求和保连续，故 $b$ 为连续上链。因此 $x=(\chi,W)$。反过来，$\chi|_U=0$，故每个该形状的符号限制到 $U$ 后为零。

若 $(\chi,w)=0$，则有连续一上链 $a:\Gamma\to M$ 满足 $da(g,l)=c(g,l)w$。置 $z(g)(q)=c(g,g^{-1}q)w-a(g)$。用进位等式在 $(g,l,l^{-1}g^{-1}q)$ 处展开，并用 $w$ 不变与 $da=cw$，可得 $z(gl)=z(g)+g z(l)$。由上面的一次上同调消失，取 $\eta$ 使 $z(g)=g\eta-\eta$。设 $F_0(q)=w-c(q,\gamma)w$。利用进位等式在 $(g,g^{-1}q,\gamma)$ 处展开，可得 $Dz(g)=gF_0-F_0$，故 $F=F_0-D\eta$ 为全群不变函数。由零次 Shapiro，存在 $U$ 固定元 $y$ 使 $F(q)=s(q)y$，其中 $s(q)$ 代表陪集。$F_0$ 只在单位陪集等于 $w$，而 $D\eta$ 的总和为零，因此对 $F$ 求和给 $\operatorname{cor}^0(y)=w$。

反过来，若 $w=\operatorname{cor}^0(y)$，用循环类与余限制的相容式 `cyclicClass_corestrictH0`，取全群类 $\alpha=0$。其限制等于 $(\chi|_U,y)=0$，故 $(\chi,w)=[\Gamma:U]\alpha=0$。 [Shapiro 引理与余限制](/proof/notes?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean#l49-discretemoduleexists_coset_section "从这组定义或引理的第一条中文小节开始") [Hilbert 90](/proof/notes?file=src%2FLib%2FClassField%2FGaloisCohomology%2FSylowReduction.lean#l124-hilbert90_unitsrep) [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCyclicNorm.lean&view=source&end=151#L122)

### L155 corestrictH0_ofBase_eq_norm

把 $U$ 固定元的余限制写回乘法，即对 $\Gamma/U$ 的各代表 $g$ 取 $g(y)$ 的乘积。每个 $g$ 在 $L$ 上给一个 $K$ 嵌入到 $\Omega$，且恰当且仅当两代表相差右侧的 $U$ 元素时，它们诱导同一嵌入，因为 $U$ 正是逐点固定 $L$ 的群。于是该陪集映射单射。陪集数为 $[L:K]$，而有限可分扩张在代数闭域中的嵌入数至多 $[L:K]$，故它是双射。由 `norm_eq_prod_embeddings`，这些因子的乘积就是 $N_{L/K}(y)$ 在 $\Omega$ 中的像。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCyclicNorm.lean&view=source&end=162#L155)

### L164 cyclicClass_eq_zero_iff_norm

由 L122，符号为零恰当且仅当 $x$ 在 $\Omega^\times$ 中的像为某个 $\ker\chi$ 固定单位的余限制。由 `DiscreteUnits.ofBase_bijective`，这些固定单位正是 $L^\times$ 的像。再用 L155 将余限制识别为域范数，最后用 $K\hookrightarrow\Omega$ 的单射性，得到 $N_{L/K}(z)=x$，这些步骤也给出反向蕴含。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCyclicNorm.lean&view=source&end=167#L164)
