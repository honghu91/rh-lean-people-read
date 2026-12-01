# 大跳跃位点的 Frobenius 间隔

### L12 fixes_emb_of_fixes_rootsOfUnity

设 $g\in G_\ell$ 逐点固定所有阶整除 $\mathrm{cycloConductor}$ 的单位根。把 $E$ 嵌入相应的有理圆分域，并把 $e:E\to\overline{\mathbb Q}_\ell$ 延拓到该域。由于 $g$ 固定本原根在延拓下的像，延拓与先延拓再作用 $g$ 这两个有理嵌入在圆分域的生成元上相等。因此它们在整个域上相等，限制回 $E$ 即得 $g(e(x))=e(x)$。 [参数域嵌入圆分域](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l104-parameterstocyclofield) · [Lean 源码](/?file=src%2FNew%2FSelmer%2FThickSpacing.lean&view=source&end=16#L12)

### L18 cmSign_spec

若复嵌入 $\sigma$ 是 CM 型选定的嵌入，则 $\operatorname{cmSign}(\sigma)=1$，其 $\sqrt{-d}$ 的取值和本原根的取值就是选定值。另一嵌入是它的复共轭，$\sqrt{-d}$ 变号且单位根取逆。因此两种情况统一为 $\sigma(\sqrt{-d})=\operatorname{cmSign}(\sigma)\sqrt{-d}$，选定嵌入在 $\zeta$ 上的值是 $\sigma(\zeta)^{\operatorname{cmSign}(\sigma)}$。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FThickSpacing.lean&view=source&end=20#L18)

### L30 placeClass_ratio

令 $\sigma=\iota_\ell^{-1}g^{-1}e$，$\sigma'=\iota_\ell^{-1}(g')^{-1}e$，取位点比 $y$ 使 $[\sigma']y=[\sigma]$。设 $g'g^{-1}$ 把 $e(\zeta)^{\ell^a}$ 提升到其 $\ell^n$ 次幂。用 CM 型把 $\sigma,\sigma'$ 在 $\zeta$ 上的值重新写成参考嵌入的值，符号分别为 $\epsilon_\sigma,\epsilon_{\sigma'}$。位点比对应的 Galois 元素在 $\zeta$ 上的指数就是位点类。代入提升关系得到两个指数之差乘 $\ell^a$ 后被 $N_1$ 整除。对每个 $m\mid N_1$ 且 $(m,\ell)=1$，可消去 $\ell^a$，故

$$
\operatorname{placeClass}_m(y)\equiv \epsilon_\sigma\epsilon_{\sigma'}\,\ell^n\pmod m .
$$

[CM 符号的取值公式](/proof/notes?file=src%2FNew%2FSelmer%2FThickSpacing.lean#l18-cmsign_spec) · [位点类乘法的取值公式](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l183-parametersphi_mul) · [Lean 源码 · 指数同余](/?file=src%2FNew%2FSelmer%2FThickSpacing.lean&view=source&end=39#L27)

### L45 not_thick_of_short_arc

设 $\ell\le kt$，$0<i<n\le27s$，且 $g'g_1^{-1}$、$g'g^{-1}$ 分别把 $e(\zeta)^{\ell^a}$ 送到其 $\ell^i$ 次幂与 $\ell^n$ 次幂。设由 $g'$ 与 $g$ 读出的位点均为厚位。若由 $g_1$ 读出的位点也是厚位，则把中间位点和另一端分别与 $g'$ 的位点相比。位点类之比分别平方后得到 $\ell^{2i}$ 和 $\ell^{2n}$，因为平方消去 CM 符号。 [位点比的指数同余](/proof/notes?file=src%2FNew%2FSelmer%2FThickSpacing.lean#l30-placeclass_ratio) · [Lean 源码 · 位点比平方](/?file=src%2FNew%2FSelmer%2FThickSpacing.lean&view=source&end=50#L43)

若 $\ell=2$，取模 $3^{\lfloor\log_3s\rfloor+5}$。厚位的类均为 $-1$，故中间位点比的平方为 $1$，要求 $4^i=1$。但 $4=1+3$ 的阶为 $3^{\lfloor\log_3s\rfloor+4}>27s\ge i$，矛盾。若 $\ell$ 为奇素数，取模 $2^{s+1}$。两个平方类满足 $(\ell^{2i})^n=(\ell^{2n})^i$，等价于两个位点类之比分别取 $2n$ 和 $2i$ 次幂后相等。三项条件迫使第一个位点类之比为 $1$，故 $\ell^{2i}\equiv1\pmod{2^{s+1}}$。二进赋值引理给出 $2^s\le(\ell+1)2i\le(kt+1)54s$。但尺度条件给出 $(kt+1)54s<2^s$，因为 $2^s=m^{22}\ge e^{11X}$，而 $s\le32X$、$k\le r\le3e^{5X}$、$t=5r$ 且 $X\ge100$。两种情形都排除中间位点为厚位。 [幂与尺度的比较](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l148-%E4%BA%8C%E6%AC%A1%E5%B9%82%E4%B8%8E-m-%E7%9A%84%E5%85%B3%E7%B3%BB) · [Lean 源码 · 两种素数的矛盾](/?file=src%2FNew%2FSelmer%2FThickSpacing.lean&view=source&end=57#L48) · [三项条件](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l22-data) · [二进赋值引理](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean#l77-two_pow_dvd_or_of_pow_eq_one "从这组定义或引理的第一条中文小节开始")

[Lean 源码](/?file=src%2FNew%2FSelmer%2FThickSpacing.lean&view=source&end=57#L45)

### L64 cmSign_eq_of_thick

设 $\ell\mid N_1d$，且由 $g,g'$ 读出的两个位点均为厚位。先设 $\ell\mid N_1$。若符号相反，由复嵌入的定义，局部 Galois 元素 $gg'^{-1}$ 把 $x=e((1+\sqrt{-d})/2)$ 送到 $1-x$。局部 Galois 作用保范数，所以两者的 $\ell$ 进范数相同。又 $x(1-x)=(d+1)/4$ 被 $\ell$ 整除，两者的范数乘积小于 $1$，故两者都小于 $1$。超度量不等式应用于 $x+(1-x)=1$ 给出矛盾。 [范数的整除性](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l47-parametersdvd_norm_c%E2%82%80) · [Lean 源码 · $\ell\mid N_1$](/?file=src%2FNew%2FSelmer%2FThickSpacing.lean&view=source&end=72#L61)

若 $\ell\nmid N_1$，由 $d$ 为素数得到 $\ell=d$。由于 $N_1$ 与 $\ell$ 互素，$g'g^{-1}$ 在 $N_1$ 次单位根上的作用是某个 $\ell^n$ 次幂。两个厚位在模 $N_0$ 下的类均为 $-1$，故位点类之比为 $1$。若 CM 符号相反，位点比公式则给出 $d^n\equiv-1\pmod{N_0}$，参数的取法排除了此同余。因此符号相同。 [厚位的模类](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l34-dataplaceclass_of_thick) · [Lean 源码 · $\ell=d$](/?file=src%2FNew%2FSelmer%2FThickSpacing.lean&view=source&end=75#L72) · [排除 $d^n\equiv-1$](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l212-parameterspow_d_ne_neg_one)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FThickSpacing.lean&view=source&end=75#L64)
