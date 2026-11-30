# 张量扩张类、Leray–Hirsch、零点系数与外代数收缩

### L37 pointFunctor

取值为单点集的常值函子。每条态射都将唯一元素送到唯一元素。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source#L37)

### L41 tensorPoint

在对象 $c$ 上记 $s_c=\rho_c([*])$。双线性张量积给出加法映射 $x\mapsto x\otimes s_c$。对 $c\to d$，由 $\rho$ 在生成元上的自然性知 $s_c$ 被送到 $s_d$，故这些映射组成自然变换。在源函子上更换对象时，方块在纯张量上由第一因子的映射律交换。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=43#L41)

### L51 exists_tensor_class

对每个函子 $M$ 用 exists_acyclic_cover 取短正合列 $0\to J_M\to P_M\to M\to0$，其中 $P_M$ 由可表函子的并自由生成，反变 Ext 的连接映射满射。逐点看，$J_M$ 是自由阿贝尔群的子群，故无挠而在 $\mathbb Z$ 上平坦。对 $N$、$J_N$ 先后使用连接满射，再用 Ext.mk₀_bijective，将 $\xi$ 写为这两个一次扩张与某个 $u\colon J_{J_N}\to K$ 的 Yoneda 复合。
 
沿 $\phi$ 限制这两条正合列，仍短正合。由于其商分别是逐点平坦的 $\phi^*N$ 和 $\phi^*J_N$，abTensor_shortExact 允许逐点张量任意 $S$。取两条所得的一次扩张并接上张量后的 $u$，定义题中的二次类。与任意齐次类交换时，$u$ 的方块由张量自然性交换，两条一次扩张各由 extClass_sign_comm 给出一个 $(-1)^{\deg y}$；两因子相乘得 $1$。按齐次分量相加，得到总 Ext 中的交换式。若 $S$ 平坦，张量是正合函子，保存扩张类和 Yoneda 复合，所构造的类就是它施于限制后 $\xi$ 的像。进一步沿 $\psi$ 限制时，三个因子都逐点限制，得到同一构造在 $\psi\circ\phi$ 和 $\psi^*S$ 上的类。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=67#L51)

### L78 lerayHirsch

将有限支撑族 $(w_i)$ 送到 $\sum_i\theta_i\circ\Phi(w_i)$。正合函子在 Ext 上的作用和与固定类的复合都可加，故按有限支撑直和的泛性质得到整数线性映射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=79#L78)

### L83 IsLerayHirschBasis

把 Leray–Hirsch 基性质定义为上述映射的双射性。等价地，每个目标总 Ext 类都恰有一个有限支撑的系数族。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source#L83)

### L85 lerayHirsch_single

有限和在单支撑族上只剩 $i$ 项，给出先施 $\Phi$ 再与 $\theta_i$ 复合的值。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=86#L85)

### L88 lerayHirsch_naturality

沿 $r$ 逐项送出 $w$ 后展开 Leray–Hirsch 的有限和。每项由给定的交换等式写为 $r'$ 施在原项上的值，再以 $r'$ 的可加性将其移到和外。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=92#L88)

### L94 lerayHirsch_mapRange_comp

在 L88 中，源端逐项前复合 $\xi$，目标端前复合 $\zeta$。正合函子保存复合，且题设给 $\Phi(\xi)=\zeta$，故各项的交换式由结合律成立。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=96#L94)

### L100 degreeTrunc

将有限支撑族写成按 $i$ 和 Ext 次数 $e$ 分解的直和坐标。在 $(i,e)$ 坐标当 $e+d_i<n$ 时施恒等，否则施零映射。将这一逐项线性运算经直和识别移回原空间。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=101#L100)

### L103 degreeTrunc_comp_precomp

与次数 $e$ 的类 $\xi$ 前复合，把次数 $m$ 的分量送到 $m+e$。由于 $m+d_i<n$ 等价于 $m+e+d_i<n+e$，在每个分量上先截断或后截断所得相同。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=105#L103)

### L107 degreeTrunc_comp_lerayHirsch

第 $i$ 项中次数 $m$ 的类施以 $\Phi$ 不变次数，再与 $\theta_i$ 复合后成为次数 $m+d_i$。因此源端保留条件 $m+d_i<n$ 与目标端按次数截断的条件一致。对全部有限支撑项相加即得交换等式。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=108#L107)

### L112 truncMap

若输入是源截断算子作用于 $x$ 的像，交换等式将其在 $\phi$ 下的像写成目标截断算子作用于 $\phi(x)$。因此 $\phi$ 限制为两个像群之间的加法同态。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=114#L112)

### L118 bijective_lerayHirsch_iff

若整个映射双射，各截断映射的单射性由限制得到。对目标截断内的类，先在全空间取原像，再把原像截断。由 L107 及截断的幂等性，像仍是原类。
 
反过来，若一个系数族被全映射杀死，则其任意截断也被杀死。对任一坐标 $(i,m)$ 取截断界 $m+d_i+1$，由截断的单射性知该坐标为零。对次数 $n$ 的单个齐次目标类，用界 $n+1$ 的满射取原像。总 Ext 的元素是有限个齐次类的和，逐项取原像后相加即得全映射满射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=125#L118)

### L127 truncMap.exact_of_exact

逐项使用未截断序列的正合性，后一个映射杀死的有限支撑族可在前一个映射下取有限支撑原像。对这个原像作界 $m$ 的截断，由 L103 它的像就是已在界 $m+e$ 内的原族。反向包含由未截断时的复合为零逐项得到。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=131#L127)

### L135 truncMap.longExact

在每个界 $n$ 上，按顺序取 $X_3,X_2,X_1$ 作第一变量的截断总 Ext 族。前两箭头保持界，连接箭头由一次扩张给出，故将界增为 $n+1$。初始界 $0$ 的群为零，首箭头单射。exact_triangle 的三处正合性经 L127 传给各截断，得到所需长正合列。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=137#L135)

### L142 lerayHirsch.longExact_hom

正合函子 $\Phi$ 将 $X$ 送到短正合列，并将其扩张类送到像列的扩张类。长正合列的三个方块分别沿两条结构态射和连接类检查。由 L94，逐项前复合与 Leray–Hirsch 映射交换；在目标单指标直和中取唯一分量即得截断方块交换。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=145#L142)

### L149 lerayHirsch.devissage

将 L142 的长正合列态射代入 LongExactSeq.Hom.four_lemma，得到逐步传播双射条件的四引理；将同一态射代入 five_lemma，得到核一侧各次数双射时中项与商的双射性等价。若函子的恒等态射为零，则该函子及其正合像的相关 Ext 各次均为零，故经 L118，各截断也双射。这正是 Devissage 的全部条件。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=152#L149)

### L154 isClosedClass_lerayHirsch

由 L118 将基性质改写为所有截断映射双射，再用 L149 中 Devissage 的封闭类结论。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=155#L154)

### L160 Devissage.bijective_of_sigma_repr

用 forall_bijective_iff_bijectiveUpTo，改证对任意 $r$ 和任意 $S$，前 $r$ 个交替的单射、满射条件成立。$r=0$ 无条件。推进一步时，用 exists_acyclic_cover 给 $S$ 取可表函子并的自由阿贝尔化作满射源。中项满足所有条件，核由归纳假设满足少一步的条件，故四引理 h.step 给出 $S$ 的下一步。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=164#L160)

### L172 lerayHirsch_bijective_of_repr

先取 $S$ 为可表函子族的并的自由阿贝尔化。对每一固定次数，H.sigma_bijective 将沿各并入映射的限制识别为到各分量 Ext 的双射，所以任意总 Ext 类由这些限制唯一确定。源端这里每个可表函子的自由阿贝尔化为投射对象，分量 Ext 只需次数零；对每个 $i$ 用 H.sigma_bijective 拼回其零次类，再由 $I$ 有限组成有限支撑族。因此源端比较是双射。依 L94，各分量的 Leray–Hirsch 方块交换，底边逐分量由假设双射；目标端比较单射便足以推出并上的 Leray–Hirsch 映射双射。现在以 L118 转入各截断，由 L149 和 L160 推到任意 $S$，再用 L118 回到总 Ext。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=184#L172)

### L201 surjective_and_dies_of_quotient_sieve

满忠实性使每个 $g\colon b\to\phi d$ 的复合 $q\mathbin{\gg}g$ 有唯一的原像 $f\colon A\to d$，由题设它在 $R(d)$ 内。反过来，$R(d)$ 中每个 $f$ 有唯一这样的 $g$。这给出 $\phi^*h_b$ 到 $R$ 的逐点双射，并因后复合而自然。
 
对 $b$ 的无环比较由 isBijective_reprBy_iff 给两件事。次数零的比较由 $F(b)$ 参数化，正次数的目标 Ext 全为零。若 $F(q)$ 满射，在次数零先把 $R$ 上的类用此双射写为 $F(b)$ 中的元素，再沿 $F(q)$ 提升到 $F(\phi A)$；在生成元上，提升给出的限制正是原类。正次数由目标为零直接满射。若 $x$ 在 $R$ 中的每条箭头下都为零，则 $F(q)x$ 在次数零比较中的值在所有生成元上为零，因为相应箭头都是 $q$ 的复合。次数零比较的单射性给 $F(q)x=0$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=213#L201)

### L217 sectionLift

把 $a$ 送到 $(\phi(a),q_a)$，把箭头 $f$ 送到以 $\phi(f)$ 为底层的元素范畴箭头。截面相容性恰给 $X(\phi f)(q_a)=q_b$。恒等和复合由 $\phi$ 的函子律及底层箭头唯一确定提升得到。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=218#L217)

### L222 sectionMap

用截面与单点常值函子到 $X$ 的自然变换之间的等价。各分量把唯一点送到 $q_c$，截面相容性就是自然性。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source#L222)

### L226 elementsProj

使用元素范畴的投影 $\pi$。对象 $(c,x)$ 投到 $c$，箭头投到其底层态射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source#L226)

### L228 Comparison.HasUnivPoints.on_elements

对 $(a,x)$ 上给定的点，先在 $a$ 上用 $h$ 取底层泛点 $(b,z,s)$，再把 $b$ 提升到 $(b,X(s)x)$。对元素范畴中的任意兼容箭头 $f$，底层泛性质给唯一分解箭头 $g$。由 $s$ 后接 $\phi(g)$ 等于 $f$ 的底层及 $f$ 的元素等式，知 $g$ 将指定元素送到目标元素，因此唯一地提升。系数映射沿投影定义，仍是原来的双射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=233#L228)

### L238 hasUnivPoints_reprBy_elements

对任意 $f\colon a.1\to b$，取元素对象 $(b,E(f)(a.2))$，配以由 $f$ 给出的箭头和底层恒等态射。任一底层 $g\colon b\to d$ 给出的兼容因子必须是 $g$ 在元素范畴中的提升；兼容条件与函子律正好保证 $g$ 把选定元素送到目标元素。提升唯一，系数映射是恒等，故满足泛点条件。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=241#L238)

### L244 tautSection

在 $(c,x)$ 处选 $x$。元素范畴箭头的定义保证这些选择相容，由 L222 得自然变换。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source#L244)

### L249 hasUnivPoints_elements

对 $x\in X(c)$，选择对象 $(c,x)$、单点及底层恒等态射。任何使给定目标元素等于 $X(f)(x)$ 的 $f$ 都唯一地提升为元素范畴箭头。相应系数映射是恒等，故双射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=251#L249)

### L253 isBijective_relFreeAb_taut

用 relFreeAb.shortExact 将相对自由化写成子函子自由化到全函子自由化的余核。沿重言截面比较这两条短正合列；生成元上两方块交换。L249 的泛点性质既给全函子的比较双射，也经 isBijective_subfunctor 给子函子的比较双射。对反变 Ext 长正合列用 five_lemma，得到余核比较各次双射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=257#L253)

### L259 bijective_total_iff_isBijective

在每个齐次分量展开总 Ext 的复合。限制后接系数映射再前复合 $\alpha$，就是 Comparison.pull 在该次数的定义。总映射因此是这些逐次映射的直和；DirectSum.map_injective 与 DirectSum.map_surjective 将其双射等价于每次双射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=263#L259)

### L265 alias L265

将 L259 从逐次比较双射推出总 Ext 映射双射的方向命名为 Comparison.IsBijective.bijective_totalH。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source#L265)

### L269 sliceEquiv

先沿元素投影限制，再沿 $n\mapsto n\otimes[x]$ 前复合，其中 $x$ 为该对象的重言截面值。用 Comparison.devissage 和 L160 检查双射性，只需验证 $N$ 是可表函子并的自由阿贝尔化；这里限制正合，且与 $\mathbb Z[X]$ 的张量逐点正合，因为各值自由。此时 freeAb.prod 将张量识别为并与 $X$ 的乘积的自由阿贝尔化。限制后的重言截面与该乘积的第二投影组成逐点拉回：第一坐标给定后，第二坐标必须是指定的重言截面值，故恰有一个提升。由 L249 和 HasUnivPoints.isBijective_of_isPullback，该比较各次双射。经上述递推及 L259 得总 Ext 上双射，从而构成加法同构。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=276#L269)

### L282 InvertsPrime

把 $\ell$ 为素数和 $A$ 为绝对整闭局部整环的结构继承下来，再要求 $\ell$ 在 $A$ 中的像可逆。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=283#L282)

### L287 TestOver

取交换 $A$-代数范畴中底环满足 IsTest 的对象所组成的满子范畴。态射仍是原范畴的全部 $A$-代数同态。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source#L287)

### L290 TestOver.toTest

先包含到交换 $A$-代数，再忘掉代数结构。每个对象自带底环为测试环的证明，所以此函子提升到测试环满子范畴。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source#L290)

### L296 locConstAlong

沿 $g$ 取测试环，再取其谱上值在 $\mathbb Z/\ell\mathbb Z$ 的局部常值函数群。环态射在谱上诱导反向映射，与它复合即为系数函子的正向映射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=297#L296)

### L303 ringOf

沿 $g$ 取代数，忘掉 $A$-代数结构，再将测试环纳入交换环范畴。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source#L303)

### L307 TorsionCoeff

给定取值为阿贝尔群的函子 $F$。要求所有对象上的所有元素被 $\ell$ 杀死，并要求 $F$ 相对于底环函子 ringOf 满足 HasZariskiDescent。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=310#L307)

### L314 IdealFamily

给每个对象 $c$ 指定 $\iota(c)$ 的理想 $I_c$，并对每条 $f\colon a\to b$ 要求 $I_b$ 等于 $I_a$ 沿 $\iota(f)$ 扩张所得的理想。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=316#L314)

### L320 killingMaps

在 $d$ 处取使 $I$ 的扩张为零的 $c\to d$。再后复合一条态射时，理想扩张等于逐次扩张，而零理想仍扩张为零，故这些子集组成子函子。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=321#L320)

### L325 Theory

除挠系数的条件外，要求对任意 $c,I,n$，从 $h_c$ 到杀死 $I$ 的箭头子函子的上同调限制满射。还要求对每个在该子函子上消失的 $x\in F(c)$，在每个含 $I$ 的极大理想外都可选 $a$，使所有把 $a$ 送成单位的箭头都杀死 $x$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=329#L325)

### L335 IdealFamily.whisker

在 $c'$ 处取 $I_{\phi(c')}$。新族沿一条箭头的扩张等式，直接应用旧族对该箭头的 $\phi$ 像的等式。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source#L335)

### L339 IdealFamily.botLocus

在 $I_c=0$ 的对象处保留单点。若此条件在 $c$ 成立，则沿任意 $c\to d$ 的理想扩张仍为零，由相容性得 $I_d=0$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=340#L339)

### L344 IdealFamily.topLocus

在 $I_c=(1)$ 时保留单点。单位理想沿含单位的环映射仍扩张成单位理想，相容性便保证这是子函子。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=345#L344)

### L347 IdealFamily.exists_notMem_eq_top

由 $I_c\not\subseteq m$ 取 $a\in I_c\setminus m$。对任意箭头，$a$ 的像属于目标理想；若该像可逆，目标理想含 $1$，故为单位理想。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=349#L347)

### L353 IdealFamily.zerosCoeff

在 $G(c)$ 中取所有在每条通往 $I_d=0$ 的箭头下消失的元素。它们是若干同态的核之交，故是加法子群。在 $c\to c'$ 下，此子群映入 $c'$ 处对应子群，因为从 $c'$ 出发的每条测试箭头可先接上 $c\to c'$。取逐点商及诱导映射，给出所需函子。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=355#L353)

### L358 IdealFamily.toZerosCoeff

在每个对象上用加法群的商映射 $x\mapsto[x]$。诱导的商群态射按代表元定义，因此商映射自然。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source#L358)

### L360 IdealFamily.bijective_toZerosCoeff

商映射总是满射。若两元素同类，其差在每条通往零理想对象的箭头下消失。在 $d$ 处可用恒等箭头，故差本身为零，得到单射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=361#L360)

### L363 IsCohomDense.isCohomEquiv_of_bijective_on

应用 LocalIso.isCohomEquiv。若 $\alpha_c$ 杀死一个截面，在任何到 $V$ 的箭头上，由自然性及该处单射，其像为零。对任意目标截面，在到 $V$ 的箭头上由该处满射取原像，故余核类也消失。按 h.of_preimage_le 将 $V$ 的上同调稠密性传给这两个消失域，满足该引理的两个条件。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=366#L363)

### L368 TestOver.exists_quotient

取 $D=B/\sqrt I$，以商映射为 $\pi$。测试环的商封闭性用于根理想，商映射的核为 $\sqrt I$ 且满射，并且 $I$ 的像为零。到任意测试环 $E$ 的 $f$ 若杀死 $I$，也杀死 $\sqrt I$，因为 $E$ 约化且相应元素的幂为零。由商环泛性质唯一分解为 $\pi$ 后接 $D\to E$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=373#L368)

### L377 exists_locConst_eq_const

局部常值性使 $s(P)$ 的纤维为开集，取其中含 $P$ 的基本开集 $D(a)$。若 $f$ 将 $a$ 送成单位，则目标环的每个素理想沿 $f$ 的逆像都在 $D(a)$ 内。因此拉回函数处处取 $s(P)$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=381#L377)

### L385 Theory.locallyConstant

局部常值函数逐点被 $\ell$ 杀死。用 HasPartitions.hasZariskiDescent 证明下降。对幂等元 $e$，其生成理想为根理想，L368 给出杀死 $e$ 的商的泛性质；函数系数对由这些幂等元给出的分割满足 hasPartitions_locConstCoeff。这里环映射取恒等，所需约化性取自测试环。
 
对任意理想 $I$，L368 将消失箭头子函子识别为商测试环所表出的函子。对恒等比较，商对象满足 L201 的无环条件。商映射满射，且测试环在相应闭谱子集上满足 locConst_comap_surjective 所需的可比性，所以局部常值函数沿商映射限制满射。由 L201 得各次 Ext 的限制满射。最后，若 $s$ 在所有杀死 $I$ 的箭头下为零，则在含 $I$ 的极大理想 $m$ 处，沿 $B\to B/m$ 评价给 $s(m)=0$。L377 给出 $m$ 外的 $a$，沿任何把它送为单位的箭头，拉回函数恒取此零值。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=395#L385)

### L401 oneLocConst

在每个对象把自由生成元送到常值函数 $1$，再作加法延拓。常值 $1$ 在所有谱映射下保持，故由 freeAb.desc 得自然变换。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=402#L401)

### L406 TorsionCoeff.onElements

沿元素投影限制，挠条件直接继承。为验证下降，固定元素对象 $a=(c,x)$ 及其上待测子函子的点 $y$。把 $c\to b$ 送到 $a\to(b,X(f)x)$，定义底层可表函子的子函子为这些提升上 $y$ 落入原子函子的箭头。其稳定性来自原子函子的稳定性，在元素范畴限制后沿 L238 的忘却映射拉回，恰是待测的子函子。
 
原来的局部覆盖条件应用于 $(b,X(f)x)$ 处 $y$ 的像，给每个极大理想所需的基本开。若把基本开元送成单位，箭头在元素范畴中的典范提升使 $y$ 落入原子函子，故底层子函子满足 Zariski 条件。先用 $M$ 的下降得底层上同调等价，再用 L238 的 isCohomEquiv_incl_iff 传到元素范畴。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=414#L406)

### L418 Theory.onElements

挠系数与 Zariski 下降由 L406。对元素对象 $a$ 及理想 $I$，杀理想的箭头条件只依赖底层箭头。L238 在可表函子和该子函子上都给比较双射，且限制方块交换，故从 $\Theta$ 的满射性得到限制满射。若一个截面在元素范畴中沿杀 $I$ 的箭头为零，则将每条底层杀 $I$ 的箭头提升到其指定像元素，即知底层也为零。应用 $\Theta$ 的 dies_near，再沿投影使用同一个基本开元即可。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=422#L418)

### L427 Theory.isLocallyEverything_ker_toZerosCoeff

取核截面 $x$ 及极大理想 $m$。若 $I_c\subseteq m$，则任何杀死 $I_c$ 的箭头都使 $I_d=0$，于是按核条件也杀死 $x$。用 $\Theta$ 的 dies_near 取 $a\notin m$，反转 $a$ 的箭头使截面为零。若 $I_c\not\subseteq m$，用 L347 取 $a\notin m$，沿这些箭头目标理想为单位理想。两种情形都使目标点落入所给并集。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=430#L427)

### L435 Theory.isCohomDense_botLocus

固定对象 $c$ 上的点，所测的是 $h_c$ 中满足 $I_d=0$ 的箭头子函子。次数零由 Yoneda 写成一个商系数截面。若其在该子函子上的限制为零，取原系数中的代表元；每个目标 $d$ 上 $I_d=0$，由 L360 可从代表元的商像为零推出原像为零。因此代表元属于定义商时除去的子群，限制单射。正次数的源 Ext 由可表函子的自由阿贝尔化具有投射性而为零。
 
对满射性，由理想族相容性，条件 $I_d=0$ 等价于箭头杀死 $I_c$。用 $\Theta$ 的限制满射，将子函子上原系数的类从 $h_c$ 提升。由于 L360 在子函子的所有点上给系数同构，push_bijective_of_points 允许将这一步与系数取商交换，故商系数的限制仍满射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=441#L435)

### L445 Theory.onZeros

商群中的每个元素可用原系数截面表示，故仍被 $\ell$ 杀死。为证 Zariski 下降，对待测子函子先沿到单点的映射拉回 L435，将比较限制到 $I=0$ 的子函子，再用上同调稠密性的传递。这个子函子的各点，以及其中待测子函子的各点，都由 L360 使系数取商给出上同调双射。原系数的 Zariski 下降于是经交换方块成为商系数的下降。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=449#L445)

### L451 TorsionCoeff.nsmul_totalH_eq_zero

系数函子的端同态环作用于总 Ext。$\ell$ 倍恒等在每个对象上按 M.killed 为零，故其作用为零；此作用正等于在总 Ext 上乘 $\ell$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=453#L451)

### L457 shortExact_nsmul_abCoker

逐对象用 $N(c)$ 的平坦性推出其在 $\mathbb Z$ 上无挠，因 $\ell\ne0$，乘 $\ell$ 单射。商映射的核是乘 $\ell$ 的像，且商映射满射。由逐点短正合判据得到该短正合列及两箭头复合为零的证明。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=460#L457)

### L462 TorsionCoeff.comp_abCoker_surjective

在 L457 的短正合列的反变总 Ext 序列中，商映射的拉回的像等于沿 $\ell\,\mathrm{id}_N$ 拉回的核。后者是乘 $\ell$，在系数 $M$ 上由 L451 为零，故前一箭头满射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=465#L462)

### L469 IdealFamily.constToZeros

把自由单点生成元送到常值 $1$ 在零点系数商中的类。若点处在单位理想域，则对任意通往零理想域的箭头，两条件使目标环为零环，其谱为空，常值函数为零。因此该映射经相对自由化的余核下降。所得值又被 $\ell$ 杀死，故再经乘 $\ell$ 的余核下降，成为所需自然变换。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=473#L469)

### L476 IdealFamily.isCohomEquiv_constToZeros

沿 $\phi$ 限制后应用 LocalIso.isCohomEquiv。源余核中的截面可写为整数 $n$ 倍生成元的类，其像由构造是常值 $n\bmod\ell$ 的类。若它在零点系数商中为零，由 $\Theta.F$ 的识别、L427 及 $F'$ 的 Zariski 下降，可在上同调稠密的箭头子函子上使拉回常值本身为零，或使目标理想为单位理想。第二种条件下相对生成元为零。第一种条件下，若目标理想真包含于环，取含它的极大理想，在其谱点评价给 $n\bmod\ell=0$；因此整数倍在乘 $\ell$ 的余核中消失。这给局部零核条件。
 
对余核，选目标类的局部常值函数代表元。对每个极大理想，L377 给出反转某个基本开元后函数成为该点的常值。取这一 $\mathbb Z/\ell\mathbb Z$ 值的整数代表，便从源余核提升这个常值类。再次用 $F'$ 的 Zariski 下降得到余核局部为零，所需各次 Ext 双射随之成立。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=488#L476)

### L492 TorsionCoeff.comp_oneLocConst_surjective

在测试环范畴取恒为零的理想族，再沿 $g$ 限制。其单位理想域只含零环对象，那里没有极大理想，故 $M$ 的 Zariski 下降将这些点上的上同调与空函子的自由化的零上同调比较。由此该域的自由化对 $M$ 无环。用 relFreeAb.shortExact 及 isCohomEquiv_quotient_of_acyclic，投向相对自由化的商映射在总 Ext 上给拉回双射。对相对自由化再取模 $\ell$，其值平坦，L462 给拉回满射；L476 给从局部常值零点系数商经 constToZeros 的拉回双射。依次复合可提升自由单点函子上的任意总 Ext 类。把所得类再沿局部常值系数到其零点系数商的映射拉回，按 L469 的生成元公式，这条复合就是沿 oneLocConst 的拉回。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=499#L492)

### L507 algebraMapInv_exteriorMap

用外代数的左乘归纳。对标量，外代数映射按 $a$ 作用，取常数项即得公式；对和用可加性；对左乘一个一次生成元的项，源和目标的常数项都为零。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=508#L507)

### L512 contraction

先沿 $\phi$ 把外代数映到 $T'\times M'$ 的外代数，再用第一投影作左收缩，最后用第二投影映到 $M'$ 的外代数。第一步对 $a$ 半线性，后两步在 $T'$ 上线性，所以复合可加并满足对 $a$ 的标量律。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=513#L512)

### L515 contraction_one

外代数映射保持 $1$，一次收缩消掉 $1$，最后的线性投影保持零。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source#L515)

### L519 exteriorMapSnd

将 $\phi$ 接第二投影取半线性映射 $M\to M'$，再取它诱导的外代数映射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source#L519)

### L521 contraction_iota_mul

先将生成元和 $x$ 送到中间的外代数，再用 contractLeft_ι_mul 展开。它给由第一坐标乘上 $x$ 的像，减去生成元左乘 $x$ 的收缩。施第二投影后，生成元变为 $\iota((\phi m)_2)$。先用 $\phi$ 再投影与由第二分量诱导的映射一致，由外代数左乘归纳在标量、相加和一次生成元左乘上验证。代入即得所述公式。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=523#L521)

### L525 contraction_mul

记 $P=\mathrm{exteriorMapSnd}(\phi)$，$D=\mathrm{contraction}(\phi)$。对左因子 $x$ 作外代数左乘归纳。标量情形由半线性及 $D(1)=0$ 得到，相加情形由可加性得到。若将 $x$ 换成 $\iota(m)x$，用 L521 展开 $D(\iota(m)xy)$ 并代入对 $D(xy)$ 的归纳式。$P$ 保存乘法，且 $s$ 在一次元上取负，故 $\mathrm{exteriorMap}(s)(P(\iota(m)x))=-\iota((\phi m)_2)\,\mathrm{exteriorMap}(s)(P(x))$。按分配律收集各项，正好得到题中两项。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FDuality%2FContraction.lean&view=source&end=527#L525)
