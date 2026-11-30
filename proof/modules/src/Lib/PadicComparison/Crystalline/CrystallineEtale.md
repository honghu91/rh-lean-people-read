# 晶体比较的周期代数与 étale 情形

### L19 类型类实例 L19

$B_{\mathrm{cris}}$ 是 $A_{\max}$ 的相应局部化，由 Localization.flat 得到所需的平坦性。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineEtale.lean&view=source#L19)

### L23 crysPeriodCoeff

将测试代数 $D$ 视为 $A_{\max}$-模，换基到 $B_{\mathrm{cris}}$ 后取底层阿贝尔群。箭头由代数态射在张量积的 $D$ 因子上诱导。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineEtale.lean&view=source&end=24#L23)

### L28 CrysPeriodAlgebra

在 $A_{\inf}$-代数结构及 IsPeriodRingPair 数据之上，要求 $\mu$ 在 $A_{\max}$ 中的像可被 $p^3$ 整除，而且它在 $B_{\mathrm{cris}}$ 中的像是单位。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineEtale.lean&view=source&end=30#L28)

### L34 ocToAmaxModPd

先将 $A_{\inf}$ 映入 $A_{\max}/\mathfrak d(A_{\max})$。由 theta_eq_zero_iff_xi_dvd，$\theta$ 的核由 $\xi$ 生成。$\xi$ 在 $A_{\max}$ 的像被 $p$ 整除，而 $p\in\mathfrak d(A_{\max})$，所以该复合消去 $\ker\theta$。由 $\theta$ 满射，按商映射的泛性质得到所求 $O_C$ 上的映射。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineEtale.lean&view=source&end=36#L34)

### L38 ocToAmaxModPd_untilt

由 theta_teichmuller，$\theta([t])=t^\sharp$。在构造的因子分解中代入 $[t]$，即得 $t^\sharp$ 的像为 $[t]$ 在周期环中的像取模 $\mathfrak d(A_{\max})$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineEtale.lean&view=source&end=39#L38)

### L44 exists_crysPeriodAlgebra

设 $m=\max(N,3)$，以 Frobenius 的 $m$ 次幂 $\sigma=\varphi^m$ 后合通常的 $A_{\inf}\to A_{\max}$ 来给出新代数结构。通常映射把 $(p,\xi)^j$ 送入 $(p^j)$。由 smul_xi_mem_span，$\sigma(\xi)$ 属于 $(p,\xi)$。又因 $\mu=[\varepsilon]-1=\xi\tau$，由 pow_p_pow_sub_mem_of_xi_dvd 得 $\sigma(\mu)\in(p,\xi)^m$，故 $p^3$ 整除其像。$\tau$ 和 $\mu$ 都整除 $\mu$，isUnit_smul_of_dvd_mu 保证它们经扭转映入 $B_{\mathrm{cris}}$ 后为单位。$A_{\max}$ 原有的 $p$-正则性和完备性给出其余字段。

$\sigma$ 固定 $\mathbf Z_p$，故直接与经 $A_{\inf}$ 得到的标量作用相同。$\sigma$ 在 Frobenius 与伽罗瓦作用的乘积中居中，故新结构映射与整个作用交换。取 $t$ 使 $y=t^\sharp$。$\sigma([t])$ 的常数系数取 untilt 是 $y^{p^m}$。由 $p^m\ge N$ 及 $p\mid y^N$，这个量被 $p$ 整除，也被 $\xi$ 的常数系数的 untilt 整除。由 untilt_dvd_iff 与 Witt.mem_span_pair_iff 得 $\sigma([t])\in(p,\xi)$，其像被 $p$ 整除，因而在除幂商环中为零。用 ocToAmaxModPd_untilt 即得 $y$ 被消去。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineEtale.lean&view=source&end=58#L44)

### L68 exists_etale_lift

用 iff_isStandardSmoothOfRelativeDimension_zero，把 $B$ 写成相对维数零的标准光滑代数，并取它的有限呈示 $P$。由 $C\to D$ 满射，呈示的系数可从 $D$ 提升到 $C$，得到呈示 $Q$。将 $Q$ 的模型在其雅可比行列式处局部化为 $T$，则雅可比成为单位，且局部化增加的生成元和关系数相等，所以 $T$ 仍是相对维数零的标准光滑代数，即 étale。呈示的换基同构把 $D\otimes_C Q$ 的模型认作 $P$ 的模型，并将待倒置的雅可比送到单位（由雅可比的换基公式和 $P$ 的条件）。张量与局部化交换，故 $D\otimes_C T\simeq B$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineEtale.lean&view=source&end=81#L68)

### L85 perfectRing_of_etale

记绝对 Frobenius 为 $F_C,F_D$，用 $F_D$ 把第二个 $D$ 视作第一个 $D$ 上的代数。沿 $C\to D$ 限制标量得到的结构映射是 $F_D\circ(C\to D)=(C\to D)\circ F_C$。$F_C$ 是同构，这个复合是 étale。由 of_restrictScalars 得 $F_D$ 本身 étale，故平坦。任一素理想沿 $F_D$ 拉回仍是自身，因为 $x^p$ 属于素理想当且仅当 $x$ 属于它。由此得忠实平坦性以及 $F_D$ 的单射性。

在依 $F_D$ 取的 $D\otimes_D D$ 上，Frobenius 是乘法映射后合结构映射，这在纯张量上由 $(x\otimes y)^p=x^p\otimes y^p$ 及张量平衡关系验证。取形式非分歧的对角元 $e$。其乘法像为 $1$，且 $e(1\otimes z)=e(z\otimes1)$。所以 $e^p=1$，可以消去 $e$。由忠实平坦的等化子性质 IsEffective.of_faithfullyFlat，每个满足 $1\otimes z=z\otimes1$ 的 $z$ 都在 $F_D$ 的像内，故 $F_D$ 满射。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineEtale.lean&view=source&end=95#L85)

### L104 crysThickening

对测试环 $S$ 先倾斜，取 $W(S^\flat)$，再换基并 $p$-进完备化得到 $D_S=\widehat{A_{\max}\otimes_{A_{\inf}}W(S^\flat)}$。倾斜是完美且 $p^\flat$-无挠的，与 $A_{\max}$ 上的 $p$-正则性一起，经 isSMulRegular_tensor_witt 及 isCompleteTorsionFree_completion 保证 $D_S$ 落在晶体测试范畴。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineEtale.lean&view=source&end=106#L104)

### L110 toPdReduction

对每个 $E$ 用除幂商映射 $E\to E/\mathfrak d(E)$。它作为 $A_{\inf}$-代数映射的条件，正是 L34 构造的因子分解在基环上的等式。晶体代数的箭头诱导商环箭头，故这些商映射组成自然变换。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineEtale.lean&view=source&end=112#L110)

### L116 testToThickening

在 $A_{\inf}$ 上将 $W(S^\flat)$ 送入厚化 $D_S$，即先取 $x\mapsto1\otimes x$ 再取完备化，随后投影到除幂商。用换基伴随延拓为 $O_C$-代数映射，并经 $\theta$ 给出的同构 $O_C\otimes_{A_{\inf}}W(S^\flat)\simeq S$ 识别源。各步都是自然的。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineEtale.lean&view=source&end=119#L116)

### L124 testToThickening_theta

thetaIso_hom_one_tmul 把 $\theta(x)$ 写成 $1\otimes x$ 在 $\theta$ 同构下的像。与定义中的逆同构消去后，换基伴随给出标量 $1$ 乘以 $1\otimes x$ 在完备化及除幂商中的像，再用 one_smul 消去该标量。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineEtale.lean&view=source&end=126#L124)

### L131 HasCrysComparison

要求沿 crysThickening 与 testToThickening 的限制，在 $D\mapsto P(D/\mathfrak d(D))$ 和 $S\mapsto P(S)$ 的上同调之间各次数双射。晶体端系数为 $B_{\mathrm{cris}}\otimes_{A_{\max}}D$，测试端取其沿厚化的拉回。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineEtale.lean&view=source&end=132#L131)

### L137 hasCrysComparison_of_witt

记 $A=\widehat{A_{\max}\otimes_{A_{\inf}}W(b)}$。晶体端将 $\operatorname{Hom}_{A_{\max}}(A,E)$ 依次经完备化泛性质及换基伴随，等同于 $\operatorname{Hom}_{A_{\inf}}(W(b),E)$。模除幂理想仍给同态集合上的双射。因为 $p=0$ 于 $E/\mathfrak d(E)$，从 $W(b)$ 到该商的映射先经常数系数降到 $b$，再用 existsUnique_witt_lift 唯一提升到 $E$。将唯一性同样用于 $W(O^\flat)$，得提升保持 $A_{\inf}$-标量。这个商对 $p$-进拓扑完备，所以由 $k$ 在完备化上双射，前合 $k$ 又给出与 $\operatorname{Hom}_{A_{\inf}}(T,E/\mathfrak d(E))$ 的双射。

测试端用 homTiltIso 及换基伴随识别 $\operatorname{Hom}(b,S^\flat)$ 和 $\operatorname{Hom}_{A_{\inf}}(W(b),S)$，再因 $S$ 完备而沿 $k$ 得 $\operatorname{Hom}_{A_{\inf}}(T,S)$。这两组识别与比较方块相容，因为由 testToThickening_theta，$W(b)$ 中的元素经两条路均给出相应的 $1\otimes x$ 在厚化商中的像。遂可用 Comparison.isBijective_congr。对识别后的比较，isAcyclicAt_almostCoeff 给出几乎系数的下降，CoeffCompBij.periodAlg_of_almostCoeff 用可表函子的平坦换基、周期环对的性质和倾斜的完美无挠性把它提升到周期代数的系数。两次 transfer 的系数映射是恒等，从而得到所求双射。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineEtale.lean&view=source&end=165#L137)

### L171 hasCrysComparison_of_etale

置 $W=A_{\inf}[G]$。由 $\theta$ 的满射性、幺半群代数上的满射性以及 exists_etale_lift，取 étale 的 $W$-代数 $T$，使 $O_C[G]\otimes_W T\simeq B$。令 $b=O^\flat[G]\otimes_W T$。$O^\flat[G]$ 完美，且换基保持 étale，故 perfectRing_of_etale 给出 $b$ 完美。$b$ 依次在 $O^\flat[G]$、$O^\flat$ 上平坦，故 $p^\flat$ 在其上正则。

给 $W(b)$ 赋 $W$-代数结构，系数用 Witt 映射而单项式用 Teichmüller 提升。常数系数映射是 $W$-线性的，满射且核为 $(p)$，而 $W(b)$ 关于此核完备。由 $T$ 的形式光滑性，用 exists_mkₐ_comp_eq_of_isAdicComplete 将 $t\mapsto1\otimes t$ 提升为 $\kappa:T\to W(b)$，使 $\kappa$ 的常数系数是原映射。系数上的构造保证它是 $A_{\inf}$-代数映射。$T\to b$ 是满的，且把换基写作 $O^\flat\otimes_{A_{\inf}}T$ 后，它正是 $T$ 模 $p$ 的约化。因此 $\kappa$ 模 $p$ 双射。用 $W(b)$ 上 $p$ 的正则性逐次消去 $p$，由 pow_dvd_of_map 和 of_dvd_sub_of_pow_dvd 得 $\kappa$ 在 $p$-进完备化上双射。

对 $(b,\kappa)$ 应用 hasCrysComparison_of_witt。由 $B\simeq O_C\otimes_{A_{\inf}}T$，换基伴随把 $\operatorname{Hom}_{O_C}(B,-)$ 识别为限制标量后的 $\operatorname{Hom}_{A_{\inf}}(T,-)$。Comparison.isClosedClass 允许沿这个同构传递晶体比较的双射性。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineEtale.lean&view=source&end=199#L171)
