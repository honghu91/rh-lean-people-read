# 函子范畴的 Ext、比较与 Čech 构造

### L18 类型类实例 L18

将函子 $F:D\to T$ 视为对象上的函数时，规定它在 $A$ 的值为 $F.\mathrm{obj}(A)$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L18)

### L21 类型类实例 L21

将自然变换 $F\to G$ 视为关于对象的函数时，在 $A$ 取其分量 $F(A)\to G(A)$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L21)

### L24 类型类实例 L24

将子函子 $U\subseteq F$ 视为关于对象的函数时，在 $A$ 取集合 $U(A)\subseteq F(A)$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L24)

### L27 AbFunctor

`AbFunctor C` 是从 $C$ 到阿贝尔群范畴的协变函子范畴，其态射是自然变换。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L27)

### L31 HasH

`HasH C` 断言阿贝尔群值函子范畴存在 `HasExt` 所指定的大宇宙 Ext 群。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L31)

### L37 cech

在每个 $A$ 取 $(m+1)$ 元组 $(e_i)$，要求所有 $p_A(e_i)$ 相同。态射 $f:A\to B$ 逐坐标施加 $E(f)$。因 $p_B E(f)=Y(f)p_A$，像仍满足共同像条件。恒等及复合逐坐标由 $E$ 的函子律得到。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source&end=38#L37)

### L41 cech.proj

在每个 $A$ 取元组的第 $j$ 个分量。由于 Čech 函子在态射上逐坐标应用 $E$，取分量与态射映射交换。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L41)

### L45 sigma

在 $A$ 取不交并 $\coprod_i X_i(A)$。对 $f:A\to B$，把 $(i,x)$ 送到 $(i,X_i(f)x)$。保持指标，故两个函子律由 $X_i$ 的对应律推出。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L45)

### L48 sigma.ι

在 $A$ 把 $x\in X_i(A)$ 送到 $(i,x)$。不交并函子在态射上保持 $i$，所以这些分量自然。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L48)

### L53 类型类实例 L53

对阿贝尔群值函子范畴应用 `HasExt.standard`，得到所选宇宙中的 Ext 结构，亦即 `HasH C`。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L53)

### L57 H

$H(N,F,n)$ 定义为阿贝尔群值函子范畴内的 $\operatorname{Ext}^n(N,F)$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L57)

### L61 freeAb

把对象值函子 $Y$ 后接自由阿贝尔群函子。在 $A$ 取 $\mathbb Z[Y(A)]$，在态射与自然变换上均按自由阿贝尔群的函子作用延拓生成元。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L61)

### L65 liftCoeff

`liftCoeff` 将 $F$ 后接 `uliftFunctor`，把各系数群及其态射提升到所用的较大宇宙。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L65)

### L69 reprFunctor

`reprFunctor` 是提升宇宙后的余 Yoneda 函子。从 $C^{\mathrm{op}}$ 中的 $A$ 得到协变函子 $B\mapsto\operatorname{Hom}_C(A,B)$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L69)

### L72 reprBy

`reprBy A` 取 `reprFunctor` 在对偶对象 $A$ 的值，即 $A$ 代表的协变集合值函子。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L72)

### L76 reprMap

对 $f:A\to B$ 在余 Yoneda 函子上作用 $f^{\mathrm{op}}$。所得 $h_B\to h_A$ 在每个对象 $T$ 将 $g:B\to T$ 送到 $g\circ f$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L76)

### L80 restrictAlong

沿 $\phi:C'\to C$ 的限制把 $N$ 送到 $N\circ\phi$，自然变换则在 $\phi(A)$ 取原分量。这是前合成的函子。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L80)

### L83 H.map

将 $\alpha:N'\to N$ 视为次数零的 Ext 类 `mk₀ α`，再作 Yoneda 前复合。从 $0+n=n$ 得保持次数 $n$ 的加法同态 $H(N,F,n)\to H(N',F,n)$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L83)

### L86 H.push

将 $\beta:F\to F'$ 视为次数零的 Ext 类，后接于 $\operatorname{Ext}^n(N,F)$。按 $n+0=n$ 读所得类，得到到 $\operatorname{Ext}^n(N,F')$ 的加法同态。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L86)

### L90 H.pushHom

把每个 $\beta:F\to G$ 送到 `H.push` 在次数 $n$ 的映射。由 `mk₀_add` 与 Yoneda 复合对后因子的加性，$\beta+\gamma$ 被送到两个对应映射之和。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L90)

### L94 CoeffAction

一个 $R$ 系数作用规定一个环同态 $R\to\operatorname{End}(F)$。用自然自态射的合成给出乘法。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L94)

### L96 类型类实例 L96

先用 `CoeffAction.act` 把 $r\in R$ 送到 $F$ 的自态射，再用 Ext 函子对第二变元的作用得到 $H(N,F,n)$ 的群自同态。函子性给出乘法和单位相容，`map_add` 给出加法相容。所得环到加法群自同态环的映射定义所需模结构。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source&end=98#L96)

### L102 IsCohomEquiv

$\alpha:N'\to N$ 对系数 $F$ 为上同调等价，指每个自然数 $n$ 上沿 $\alpha$ 的 `H.map` 都是双射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L102)

### L106 Comparison

从 $C$ 上的系数 $F$ 到 $C'$ 上的系数 $F'$ 的比较数据包含函子 $\phi:C'\to C$ 及自然变换 $F\circ\phi\to F'$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L106)

### L109 Comparison.id

在比较数据中取 $\phi=\mathrm{id}_C$，并取 $F$ 的恒等自然变换为系数映射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L109)

### L113 Comparison.pull

先沿 $\phi$ 限制 Ext 类，得到第一、第二变元都被限制的类。再沿系数映射 $F\circ\phi\to F'$ 后推，最后沿 $\alpha:N'\to N\circ\phi$ 前拉。三个次数 $n$ 加法映射的复合定义 `Comparison.pull`。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source&end=115#L113)

### L119 toArrowFunctor

给定自然变换 $p:F\to G$，在 $A$ 取箭头 $p_A$。对 $f:A\to B$ 取由 $F(f),G(f)$ 给出的交换方块。其交换性是 $p$ 的自然性，函子律来自 $F,G$。这就是对求值函子在箭头范畴上作作用。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L119)

### L123 cechFunctor

先把 $p:E\to Y$ 送到上述以对象 $A$ 为指标的箭头 $p_A$，再沿 Čech 构造求 $(m+1)$ 重纤维幂。态射在每个对象施加交换方块在源端的映射于所有坐标。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L123)

### L127 fibreProd

在 $A$ 取所有 $(w,e)\in W(A)\times E(A)$ 满足 $u_A(w)=p_A(e)$。对 $f:A\to B$ 送到 $(W(f)w,E(f)e)$。由 $u,p$ 的自然性，共同像等式保持，恒等及复合逐坐标成立。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source&end=128#L127)

### L131 fibreProd.fst

取纤维积元素的 $W(A)$ 分量。由于纤维积的态射逐坐标定义，第一投影自然。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L131)

### L134 fibreProd.snd

取纤维积元素的 $E(A)$ 分量。由于纤维积的态射逐坐标定义，第二投影自然。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L134)

### L137 pointMap

给定 $y\in Y(A)$，由提升宇宙后的余 Yoneda 等价 `uliftCoyonedaEquiv` 取其反像。具体在 $B$ 上将 $f:A\to B$ 送到 $Y(f)y$，其自然性由 $Y$ 的复合律给出。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L137)

### L141 sigma.desc

给定 $f_i:X_i\to Y$，在 $A$ 将不交并的元素 $(i,x)$ 送到 $(f_i)_A(x)$。态射保持指标，故每个自然性方块化为对应 $f_i$ 的自然性。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source&end=142#L141)

### L145 CategoryTheory.Subfunctor.whisker

对 $A\in C'$ 取 $U(\phi(A))\subseteq Y(\phi(A))$。对 $f$ 的封闭性由 $U$ 的子函子条件应用于 $\phi(f)$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L145)

### L149 IsCohomDense

对每个对象 $A$ 和 $y\in Y(A)$，沿对应的点映射 $h_A\to Y$ 取 $U$ 的原像子函子。要求该原像的包含在取自由阿贝尔群后，对 $F$ 在所有次数诱导 Ext 双射。这是 `IsCohomDense` 的条件。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L149)

### L153 IsIdemQuotient

对于 $\pi:A\to B$ 和 $e\in\iota(A)$，要求 $\iota(\pi)e=0$。对任意 $f:A\to B'$ 满足 $\iota(f)e=0$，须存在唯一 $g:B\to B'$ 使 $g\circ\pi=f$。另外要求 $\iota(\pi)$ 满射，且核包含于主理想 $(e)$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source&end=154#L153)

### L158 HasPartitions

`HasPartitions` 指定两项性质。每个对象 $A$ 和 $\iota(A)$ 中非 $1$ 幂等元 $e$ 有一个满足 `IsIdemQuotient` 的商箭头。另若 $A\to B_1,B_2$ 在底环上共同给出到乘积的双射，则它们在 $F$ 的值上也共同给出到乘积的双射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source&end=161#L158)

### L165 IsLocallyEverything

对每个 $A$、$y\in Y(A)$ 和 $\iota(A)$ 的极大理想 $\mathfrak m$，要求可取 $a\notin\mathfrak m$，使任意将 $a$ 送为单位的测试态射 $f:A\to B$ 都有 $Y(f)y\in U(B)$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source&end=166#L165)

### L170 HasZariskiDescent

`HasZariskiDescent` 要求满足 `IsLocallyEverything` 的每个子函子都对系数 $F$ 上同调稠密，即满足 `IsCohomDense`。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L170)

### L172 IsLocallyEverything.whisker

给定 $A\in C'$、$y\in Y(\phi(A))$ 和 $\iota(\phi(A))$ 的极大理想，将原条件用于 $\phi(A)$，取所得 $a$。若 $f:A\to B$ 使 $a$ 的像为单位，就对 $\phi(f)$ 使用原条件，得到 $Y(\phi(f))y\in U(\phi(B))$，亦即所求的限制后成员关系。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source&end=173#L172)

### L176 IsPointwiseSurjective

`IsPointwiseSurjective` 要求自然变换 $p:E\to Y$ 在每个对象 $A$ 的分量 $p_A:E(A)\to Y(A)$ 满射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L176)

### L181 freeAbMap

对 $u:Y'\to Y\circ\phi$ 逐点取自由阿贝尔群同态，把生成元 $y$ 送到 $u_A(y)$ 所对应的生成元。逐点构造把右端识别为 $(\mathbb Z[Y])\circ\phi$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L181)

### L185 IsComparableRing

给定 $f:A\to R$，`IsComparableRing` 要求每对 $a,b\in R$ 都有 $A$ 中的幂等元 $e$，满足 $a\mid f(e)b$ 和 $b\mid (1-f(e))a$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source&end=186#L185)

### L190 Cancels

在 $V$ 上的自由阿贝尔群中，令 $[v_i]$ 为 $v_i$ 的基元素。`Cancels` 定义为 $\sum_{i\in I}m_i[v_i]=0$。按基元素比较系数，它等价于在每个纤维上这些整数的和为零。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L190)

### L192 Cancels.mono

由 $v'$ 经 $v$ 分解，在 $v$ 的像上指定 $v_i\mapsto[v'_i]$，该指定与选择 $i$ 无关。在其余点取零，并由自由阿贝尔群的泛性质延拓为群同态 $\mathbb Z[V]\to\mathbb Z[V']$。将它施加于 $\sum_i m_i[v_i]=0$ 就得到 $\sum_i m_i[v'_i]=0$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source&end=193#L192)

### L197 piAbFunctor

在 $A$ 取乘积群 $\prod_iF_i(A)$，对 $f:A\to B$ 逐分量取 $F_i(f)$。乘积映射是群同态，函子律逐分量由 $F_i$ 给出。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L197)

### L200 piAbFunctor.π

在 $A$ 取乘积的第 $i$ 个投影群同态。逐分量的态射定义保证它与 $F_i(f)$ 交换，因而自然。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L200)

### L203 AllBijective

对于类型依赖于 $i$ 的一族映射 $f_i:A_i\to B_i$，`AllBijective` 表示每个 $f_i$ 都是双射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source#L203)

### L207 isoOfAppBijective

每个 $\gamma_A$ 的底层函数双射，故在集合范畴为同构。遗忘函子反映同构，所以每个 $\gamma_A$ 在 $D$ 中为同构。由 `NatTrans.isIso_iff_isIso_app`，$\gamma$ 本身为同构，`asIso` 给出所需函子同构。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FDefs.lean&view=source&end=209#L207)
