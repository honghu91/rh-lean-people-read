# 大跳跃位点的 Frobenius 间隔

### L12 fixes_emb_of_fixes_rootsOfUnity

设 $g\in G_\ell$ 固定所有 $\mathrm{cycloConductor}$ 次单位根。$E$ 嵌入由一个这样的本原单位根生成的有理圆分域，而给定的 $e:E\to\overline{\mathbb Q}_\ell$ 可延拓到该域。延拓映射与先延拓再作用 $g$ 的映射在本原根上相等，故在圆分域上相等，限制回 $E$ 即得 $g(e(x))=e(x)$。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FThickSpacing.lean&view=source&end=16#L12)

### L18 cmSign_spec

若复嵌入 $\sigma$ 是 CM 型选定的嵌入，则 $\operatorname{cmSign}(\sigma)=1$，其 $\sqrt{-d}$ 的取值和本原根的取值就是选定值。另一嵌入是它的复共轭，$\sqrt{-d}$ 变号且单位根取逆。因此两种情况统一为 $\sigma(\sqrt{-d})=\operatorname{cmSign}(\sigma)\sqrt{-d}$，选定嵌入在 $\zeta$ 上的值是 $\sigma(\zeta)^{\operatorname{cmSign}(\sigma)}$。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FThickSpacing.lean&view=source&end=20#L18)

### L30 placeClass_ratio

令 $\sigma=\iota_\ell^{-1}g^{-1}e$，$\sigma'=\iota_\ell^{-1}(g')^{-1}e$，取位点比 $y$ 使 $[\sigma']y=[\sigma]$。设 $g'g^{-1}$ 把 $e(\zeta)^{\ell^a}$ 提升到其 $\ell^n$ 次幂。用 CM 型把 $\sigma,\sigma'$ 在 $\zeta$ 上的值重新写成参考嵌入的值，符号分别为 $\epsilon_\sigma,\epsilon_{\sigma'}$。位点比对应的 Galois 元素在 $\zeta$ 上的指数就是位点类。代入提升关系得到两个指数之差乘 $\ell^a$ 后被 $N_1$ 整除。对每个 $m\mid N_1$ 且 $(m,\ell)=1$，可消去 $\ell^a$，故

$$
\operatorname{placeClass}_m(y)\equiv \epsilon_\sigma\epsilon_{\sigma'}\,\ell^n\pmod m .
$$

[Lean 源码 · 指数同余](/?file=src%2FNew%2FSelmer%2FThickSpacing.lean&view=source&end=39#L27)

### L45 not_thick_of_short_arc

假定 $\ell\le kt$，$0<i<n\le27s$。相对于同一个端点，另外两个嵌入由 $\ell^i,\ell^n$ 次幂读出。设两端都是大跳跃位点。若中间也是，则位点比在合适模数上的平方分别为 $\ell^{2i}$ 和 $\ell^{2n}$，因为平方消去 CM 符号。 [Lean 源码 · 位点比平方](/?file=src%2FNew%2FSelmer%2FThickSpacing.lean&view=source&end=50#L43)

若 $\ell=2$，取模 $3^{\lfloor\log_3s\rfloor+5}$。大跳跃位点的类均为 $-1$，所以位点比的平方为 $1$，要求 $4^i=1$。但 $4$ 的阶为 $3^{\lfloor\log_3s\rfloor+4}>27s\ge i$。若 $\ell$ 为奇素数，改取模 $2^{s+1}$。两个平方类有关系 $(\ell^{2i})^n=(\ell^{2n})^i$。数据的三项条件以 $2i,2n$ 应用，迫使中间的位点比为 $1$，从而 $\ell^{2i}\equiv1\pmod{2^{s+1}}$。二进赋值引理于是给 $2^s\le(\ell+1)2i$，与数据的尺度 $\ell\le kt$、$i\le27s$ 矛盾。因此中间位点不属于大跳跃集。 [Lean 源码 · 两种素数的矛盾](/?file=src%2FNew%2FSelmer%2FThickSpacing.lean&view=source&end=57#L48) · [三项条件](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l22-data) · [二进赋值引理](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean#l77-two_pow_dvd_or_of_pow_eq_one "从这组定义或引理的第一条中文小节开始")

[Lean 源码](/?file=src%2FNew%2FSelmer%2FThickSpacing.lean&view=source&end=57#L45)

### L64 cmSign_eq_of_thick

设 $\ell\mid N_1d$，且两个嵌入读出的大跳跃位点均在指定集合中。若 $\ell\mid N_1$，符号相反会使某个局部 Galois 元素把 $x=e((1+\sqrt{-d})/2)$ 送到 $1-x$，故二者的 $\ell$ 进范数相同。又 $x(1-x)=(d+1)/4$ 被 $\ell$ 整除，迫使两者范数都小于 $1$。这与超度量不等式应用于 $x+(1-x)=1$ 矛盾。 [Lean 源码 · $\ell\mid N_1$](/?file=src%2FNew%2FSelmer%2FThickSpacing.lean&view=source&end=72#L61)

若 $\ell\nmid N_1$，由 $d$ 为素数得到 $\ell=d$。在与 $\ell$ 互素的单位根群上，局部作用是升到 $\ell^n$ 次幂。两个大跳跃位点在模 $N_0$ 下的类均为 $-1$，故其比为 $1$。若 CM 符号相反，位点比公式则给 $d^n\equiv-1\pmod{N_0}$。项目的二次域参数排除了这个同余，因此两个符号相同。 [Lean 源码 · $\ell=d$](/?file=src%2FNew%2FSelmer%2FThickSpacing.lean&view=source&end=75#L72) · [排除 $d^n\equiv-1$](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l212-parameterspow_d_ne_neg_one)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FThickSpacing.lean&view=source&end=75#L64)
