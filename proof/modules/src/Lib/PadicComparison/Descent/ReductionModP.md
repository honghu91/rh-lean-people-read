# 模 p 约化与比较中的系数构造

### L23 asModules

对每个交换 $S$-代数，先忘掉交换代数的限制，再取底层 $S$-模。将这两个忘却函子合在给定 $\Phi$ 后。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L23)

### L26 tensorWith

对象 $X$ 送到 $M\otimes_S X$，用左因子上的作用作为 $T$-模结构。箭头送到 $1_M\otimes f$，由张量函子律保持恒等及复合。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=27#L26)

### L29 类型类实例 L29

张量在箭头上保持加法。在纯张量上，$1\otimes(f+g)$ 与 $(1\otimes f)+(1\otimes g)$ 都把 $m\otimes x$ 送到 $m\otimes(fx+gx)$。生成性给出箭头相等。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L29)

### L34 tensorWith.mk

每个对象上的映射取 $x\mapsto m\otimes x$，是加群同态。对任一结构箭头，张量作用将 $m\otimes x$ 送到 $m\otimes f(x)$，给出自然性。再取底层系数函子的记法。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=35#L34)

### L39 baseChangeMap

对 $m,z$，取 $z$ 沿系数映射 $x\mapsto m\otimes x$ 的上同调推前。张量在 $m$ 中可加且上同调推前对系数箭头可加，故该式双加。又 $sm\otimes x=m\otimes sx$，由推前的复合律得到 $S$-平衡关系，于是用张量泛性质定义加群映射。对纯张量验证 $tm\otimes x=t(m\otimes x)$ 与推前相容，按张量加法归纳推广，得到 $T$-线性。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=44#L39)

### L48 FP

固定上同调的第一变量 $N$。平坦换基条件要求对所有交换环同态 $S\to T$、底层 $S$-模平坦且标量作用相容的 $T$-模 $M$、所有 $S$-模值系数函子 $\Phi$ 及所有次数 $n$，映射 $M\otimes_S H^n(N,\Phi)\to H^n(N,M\otimes_S\Phi)$ 均双射。 [上同调上的换基映射](/proof/notes?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean#l39-basechangemap) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=50#L48)

### L56 coeffMap

将自然变换与取底层阿贝尔群及所需的宇宙提升函子后合。由函子性得到系数自然变换。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L56)

### L60 Comparison.ofModuleHom

以 $\varphi$ 为比较的函子，以 $\beta$ 经 coeffMap 所得的箭头为比较的系数映射。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L60)

### L64 Comparison.restrict

沿 $\varphi$ 取限制后的系数函子，对系数取恒等映射作为比较数据。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L64)

### L68 algBaseChange

将 $B$ 送到 $T\otimes_S B$，$S$-代数箭头 $f$ 送到 $1_T\otimes f$。在纯张量上验证保持乘法、单位及从 $T$ 来的标量；箭头的恒等与复合由张量函子律给出。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L68)

### L71 not_isUnit_p

若 $p$ 是单位，则它的每个幂都是单位，因而整除 $1-0$。完备性中的分离部分与 eq_of_forall_pow_dvd_sub 会推出 $1=0$，与非平凡性矛盾。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=72#L71)

### L78 IsCell

一个 cell 是对 $(p)$ 进完备的绝对整闭赋值整环，并要求 $p\ne0$。由非平凡完备环中的非单位引理，$p$ 也是非单位。 [非平凡完备环中的非单位引理](/proof/notes?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean#l71-not_isunit_p) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=79#L78)

### L83 PadicTest

取非空索引集及其上一族 cell。各分量给出交换环和 IsCell 结构。最后提供 $\mathcal O_C$ 到这些环的直积的环同态。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=89#L83)

### L98 PadicTest.ProdRing

取所有分量 $c.\mathrm{Cell}(i)$ 的笛卡尔积，各环运算按坐标逐项定义。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L98)

### L100 PadicTest.类型类实例 L100

测试的结构环同态 $\mathcal O_C\to\prod_i\mathrm{Cell}(i)$ 通过 RingHom.toAlgebra 给出代数结构。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L100)

### L102 PadicTest.类型类实例 L102

从 $c$ 到 $d$ 的箭头取其直积环间的 $\mathcal O_C$-代数同态。恒等箭头取恒等同态，复合取同态复合，范畴律继承自代数同态。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=103#L102)

### L105 PadicTest.类型类实例 L105

由索引集非空选一项，该分量是非平凡整环。直积中的 $0$ 和 $1$ 在此坐标不同。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L105)

### L107 PadicTest.isAdicComplete_prodRing

直积中被 $p^n$ 整除等价于逐坐标被 $p^n$ 整除。若某个元素被所有 $p^n$ 整除，则逐坐标由完备性中的分离条件为零。对相容的模幂近似，在每一分量由预完备性选极限，再合成直积元素。逐坐标的同余给出直积的同余。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=109#L107)

### L112 PadicTest.TiltRing

取 PreTilt，即把模 $p$ 剩余环沿 Frobenius 取逆极限。测试的倾斜环是满足分量相容式 $x_{n+1}^p=x_n$ 的序列。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L112)

### L114 PadicTest.类型类实例 L114

将测试结构同态逐项约化并施于倾斜的相容序列，得到 $\mathcal O^\flat\to c^\flat$ 的环同态。由其给出代数结构。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L114)

### L118 PadicTest.twist

将结构映射预合 $g$ 对 $\mathcal O_C$ 的环自同构。原箭头仍与新的结构映射交换，因为原来交换的等式两边都预合了同一自同构。底层同态的恒等与复合保持。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=119#L118)

### L123 PadicTest.algFunctor

对象取带有给定 $\mathcal O_C$ 结构的直积环，箭头取定义中的同一代数同态，故函子律直接继承。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L123)

### L127 PadicTest.ringFunctor

在 algFunctor 之后忘掉 $\mathcal O_C$-代数结构，得到测试的底层交换环函子。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L127)

### L130 PadicTest.tilt

对象取倾斜环，箭头取由模 $p$ 映射在 Frobenius 相容序列上逐项诱导的环映射。原箭头与 $\mathcal O_C$ 的结构映射交换，故倾斜后仍交换。倾斜映射保持恒等和复合，给出所需函子。 [倾斜映射保持复合](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean#l27-tiltmap_comp) · [恒等映射的倾斜](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FCpIntegers.lean#l25-tiltmap_id) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=131#L130)

### L139 algCompletion

将 $S$-代数送到 $(p)$ 进完备化，并沿代数箭头施加 adicMap。结构标量的相容以及两个函子律可在完备化的每个商上验证。各商上都是原箭头的模 $p^n$ 映射，且商由原代数满射，故等式成立。由 ext_evalₐ 合并各层。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=141#L139)

### L145 类型类实例 L145

$\mathcal O_C$ 已有整环、赋值环、完备及绝对整闭实例。特征零给出 $p\ne0$，从而组装 IsCell。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L145)

### L147 类型类实例 L147

Witt 首坐标是 $A_{\inf}\to\mathcal O^\flat$ 的环同态。用它赋予 $\mathcal O^\flat$ 以 $A_{\inf}$-代数结构。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L147)

### L149 类型类实例 L149

Fontaine 映射 $\theta:A_{\inf}\to\mathcal O_C$ 是环同态。用它赋予 $\mathcal O_C$ 以 $A_{\inf}$-代数结构。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L149)

### L153 wittFunctor

对 $k$-代数 $b$ 取 $W(b)$，$S$ 的结构映射由 $S\to W(k)\to W(b)$ 给出。对箭头 $b\to b'$ 用逐坐标的 WittVector.map。标量相容由原箭头的代数相容性逐坐标得到，恒等与复合也由 Witt 映射保持。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=155#L153)

### L159 periodAlg

依次取 $W(b)$、沿 $A_{\inf}\to T$ 扩标量，再对 $(p)$ 完备化。因此对象的值为 $\widehat{T\otimes_{A_{\inf}}W(b)}$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L159)

### L163 testPoints

先取 $R$ 上的点函子。一个 $p$ 进测试通过其结构环成为 $R$-代数。限制点函子到这些测试，就得到在每个测试的直积环上取点的函子。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=164#L163)

### L168 exists_compatible_roots

由绝对整闭性，每个单位有任意正整数次根，而单位的根仍是单位。故单位群用加法记号是可除的 $\mathbb Z$-模。由 Baer 判据，这种模可沿单射 $\mathbb Z\hookrightarrow\mathbb Q$ 延拓同态。将整数 $n$ 先送到 $x^n$，延拓后在 $1$ 的值仍为 $x$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=172#L168)

### L179 exists_ringHom_of_locallyConstant

对每个局部常值函数 $x$，在素点 $\mathfrak q$ 处取 $x(\mathfrak q)$ 的像于 $S_{\mathfrak q}$。在 $\mathfrak q$ 的一个开邻域上，$x$ 等于常值 $x(\mathfrak q)$，该截面可用分母 $1$ 表示，故这些值组成结构层的整体截面。逐点保持环运算，得到到整体截面的环同态。再用 globalSectionsIso 将整体截面识别为 $S$；在茎上仍是原局部化值。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=184#L179)

### L189 locConst_comap_surjective

由开闭集指示函数的生成引理，只需提升每个开闭集的任意常值指示函数。设开闭集由 $S'$ 中的幂等元 $y$ 给出。对 $y,1-y$ 用比较性，取 $S$ 中幂等元 $e$ 使 $y\mid f(e)(1-y)$、$1-y\mid(1-f(e))y$。第一式乘 $1-y$ 给 $f(e)(1-y)=0$，第二式乘 $y$ 给 $(1-f(e))y=0$，故 $f(e)=y$。取 $e$ 的开闭集上具有相同常值的指示函数，其拉回就是目标函数。 [开闭集指示函数的生成引理](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FTestRings.lean#l21-locallyconstant_mem_of_indicator) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=192#L189)

### L196 locConstAlg

对象取 $\operatorname{Spec}S$ 到 $\mathbb F_p$ 的局部常值函数，环与代数结构逐点给出。对环同态通过谱上的连续映射预复合。谱的反变性和再次预复合的反变性合成所需协变函子。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=197#L196)

### L199 类型类实例 L199

$\mathcal O^\flat$ 的特征为 $p$，用 ZMod.algebra 取 $\mathbb F_p$ 到它的标准代数结构。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L199)

### L201 派生实例 L201

$C^\flat=\operatorname{Frac}(O^\flat)$。$O^\flat$ 已由 `ZMod.algebra` 成为 $\mathbb F_p$-代数。将其结构映射与分式域嵌入复合，得到 $C^\flat$ 的 $\mathbb F_p$-代数结构。这个复合等式也给出 $\mathbb F_p\to O^\flat\to C^\flat$ 的标量塔。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L201)

### L203 perfectRing_locConstAlg

$\mathbb F_p$ 每个元素的 $p$ 次幂等于自身。因此在局部常值函数上逐点取 $p$ 次幂是恒等，由外延性为双射，得到完美性。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=204#L203)

### L207 pFlat

取 $\xi$ 的第零个 Witt 坐标，也就是它模 $p$ 的像，记作 pFlat。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L207)

### L210 IsPerfectTorsionFree

对 $\mathcal O^\flat$-代数同时要求 Frobenius 双射，以及乘 pFlat 的标量作用单射。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L210)

### L213 IsReductionMod

要求 $f$ 满射，且其零纤维恰好等于按 $m$ 作倍乘所得的像，即对每个 $a$，$f(a)=0$ 当且仅当存在 $b$ 使 $a=m\cdot b$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L213)

### L218 witt_reduction_spec

若 $S$ 只有一个元素，Witt 环也只有一个元素，满射、正合、完备及坐标判据均直接成立。否则由 $M\to S$ 得 $S$ 的特征为 $p$。首坐标由 Teichmüller 提升满射。由 mem_span_p_pow_iff_le_coeff_eq_zero，属于 $(p^k)$ 恰是前 $k$ 个坐标为零；取 $k=1$ 给出首坐标的核及模 $p$ 约化。完美性给出乘 $p$ 单射（eq_zero_of_p_mul_eq_zero）与 Witt 环的 $p$ 进完备结构，于是得到所列各项。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=225#L218)

### L230 pFlat_ne_zero

若首坐标 pFlat 为零，则 Witt 向量的整除判据给出 $p\mid\xi$，与已证的非整除性矛盾。 [ξ 不被 p 整除](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean#l164-not_p_dvd_xi) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source#L230)

### L232 not_isUnit_pFlat

若 pFlat 为单位，Witt 首坐标的单位判据将推出 $\xi$ 为单位，与 $\xi$ 是素元矛盾。 [Witt 首坐标的单位判据](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean#l27-ainfisunit_iff_isunit_constantcoeff) · [ξ 的素性](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean#l230-ainfprime_xi) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=233#L232)

### L235 IsReductionMod.lTensor

模约化给出 $M\xrightarrow{m}M\xrightarrow{f}M'\to0$ 正合。左张量是右正合的，故张量后 $1\otimes f$ 仍满射，其核等于 $1\otimes m$ 的像。这个标量箭头就是乘 $m$，所以仍是模 $m$ 约化。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=237#L235)

### L239 IsReductionMod.bijective_rTensor

由张量右正合性，$f\otimes1$ 仍满射，核为乘 $m$ 的像。因 $m$ 杀掉 $L$，在纯张量上可把 $m$ 移到 $L$ 因子，故张量上乘 $m$ 为零。其像为零，给出单射。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=241#L239)

### L243 tmul_ext

用张量归纳。零处两映射都为零，纯张量处由假设，和的情形由两映射都保持加法。再用函数外延性。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=245#L243)

### L247 类型类实例 L247

在 Bézout 整环上，flat_iff_torsion_eq_bot_of_isBezout 刻画平坦当且仅当挠子模为零。无挠性给出挠子模为零，故平坦。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=248#L247)

### L250 isTorsionFree_of_dvd_pow

任取非零 $t\in S$。若 $t x=0$，用 $t\mid\pi^n$ 将等式乘相应商，得到 $\pi^n x=0$。乘 $\pi$ 单射使其各次幂也单射，故 $x=0$，得到无挠性。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=251#L250)

### L253 isSMulRegular_tensor_of_flat_mod

设 $O$ 与 $M'$ 分别由 $S$ 与 $M$ 模 $m$ 约化所得，$M'$ 是平坦 $O$-模，且 $m$ 在 $L$ 和 $M$ 上都作用单射。取自由模 $P=S^{(L)}$ 满射到 $L$，核为 $J$。若 $j\in J\cap mP$，写 $j=mp$。由于 $m$ 在 $L$ 上的作用单射，$p$ 在 $L$ 中的像为零，故 $p\in J$。因此 $J\cap mP=mJ$，模 $m$ 后的包含 $J/mJ\to P/mP$ 单射。由 $O=S/mS$、$M'$ 在 $O$ 上平坦及张量换基，$J\otimes_S M'\to P\otimes_S M'$ 也单射。现在取被 $m$ 杀掉的 $u\in L\otimes_S M$，把它提升为 $v\in P\otimes_S M$。由张量右正合性，$mv$ 来自某个 $w\in J\otimes_S M$。在 $P\otimes_S M'$ 中它的像为零，由刚证单射性，$w$ 在 $J\otimes_S M'$ 中的像也为零。对 $M\to M'$ 使用张量右正合性，得 $w=mw_0$。故 $v$ 减去 $w_0$ 在 $P\otimes_S M$ 中的像后被 $m$ 杀掉。因 $P$ 自由且 $m$ 在 $M$ 上作用单射，这个差为零，故 $u=0$。 [张量保持模约化](/proof/notes?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean#l235-isreductionmodltensor) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FReductionModP.lean&view=source&end=263#L253)
