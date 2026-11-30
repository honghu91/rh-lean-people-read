# Kummer 正合列、射影直线的陈类与杯积

### L23 kummerSeq

在每个对象 $c$ 上把单位群记作加法群，取从 $\mathbb Q$ 到它的加法同态群。支撑环的单位群映射给同态群之后合成，因而与在 $1$ 处求值交换。对这个求值自然变换取核复形。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=24#L23)

### L28 tateModule

取 Kummer 核复形的首项。在对象 $c$ 上，它是满足 $\chi(1)=1$ 的相容根系群，其中单位群的中性元以乘法记号写为 $1$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source#L28)

### L30 类型类实例 L30

若正整数 $n$ 满足 $nt=nt'$，在 $s/n$ 处求值。加法性及 $n(s/n)=s$ 给出 $t(s)=t'(s)$。所以整个同态群无整数挠，求值核也无挠。用整数上无挠模平坦的实例逐对象得到平坦性。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=34#L30)

### L41 shortExact_kummerSeq

测试环绝对整闭。对各对象单位群中的任意 $y$，用 exists_compatible_roots 取 $\chi$ 使 $\chi(1)=y$，故求值逐对象满射。kerComplex_shortExact 即给所需短正合列。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=43#L41)

### L47 cyclotomicRootSystem

第 $\ell$ 个分圆多项式首一且次数为正，绝对整闭性给一根 $\zeta$。isRoot_of_unity_of_root_cyclotomic 使 $\zeta^\ell=1$，故 $\zeta$ 可视为单位。选兼容根系 $x$ 使 $x(1)=\zeta$，取 $\chi=\ell x$（根系群使用加法记号）。它在 $1$ 处为 $\zeta^\ell=1$，在 $1/\ell$ 处为 $x(1)=\zeta$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=51#L47)

### L56 tateGen

沿各代数结构映射把 cyclotomicRootSystem 送入测试环的单位群。结构映射保单位元，故像仍在求值核。测试态射与结构映射交换，所以这些元素相容，并由 freeAb.desc 从单点的自由阿贝尔群延拓。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=59#L56)

### L63 isCohomEquiv_tateGen

记选定根系为 $\varepsilon$。在测试态射 $c\to d$ 后局部化于极大理想 $\mathfrak m$，将 $t(1/\ell)$ 映入该局部环的 $\ell$ 次单位根群。借 isRoot_cyclotomic_iff，选定根系的像给本原根；局部环处的赋值子环条件与 $\ell$ 可逆性给该引理和单位根群的循环性。核方面，若 $s\otimes\varepsilon=0$，用这个单位根求值及由本原根给出的与 $\mathbb Z/\ell$ 的同构构造配对，得到非零标量乘 $s$ 为零。$S'(c)$ 被 $\ell$ 杀死，故 $s=0$。余核方面，只需按纯张量 $s\otimes t$ 验证。选整数 $i$ 使 $t$ 和 $i\varepsilon$ 的局部单位根像相同；由局部化等式取 $a\notin\mathfrak m$，使每个使 $a$ 可逆的后续测试都把 $(t-i\varepsilon)(1/\ell)$ 送到 $1$。此时预合成有理数上的 $r\mapsto r/\ell$ 给求值核内的根系，并且乘 $\ell$ 后恰为 $t-i\varepsilon$ 的像。于是对应纯张量为零，原纯张量在 $\varepsilon$ 所生成的像中。用余核的加法性及 $F$ 的 Zariski 下降将这些局部消失条件送入 LocalIso.isCohomEquiv。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=90#L63)

### L94 TorsionCoeff.tateAction

由 isCohomEquiv_tateGen，沿 $m\mapsto m\otimes\varepsilon$ 拉回在零次 Ext 中满射。用其满射逆函数选择恒等类的原像，作为 Tate 作用。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=95#L94)

### L100 TorsionCoeff.tateGen_comp_tateAction

利用类 $y$ 对张量取点映射的自然性及复合结合律，把拉回移到 Tate 作用一侧。由 tateAction 的选择，沿生成元拉回该作用是恒等类，故复合还原为 $y$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=102#L100)

### L106 TorsionCoeff.tateAction_comm

沿源端乘上 $\varepsilon$ 的映射拉回；由 isCohomEquiv_tateGen 在总 Ext 上的单射性，只需核对拉回。右边用 tateGen_comp_tateAction 化为 $T$。左边先对 $K$ 的恒等类应用同一引理，再限制到 $C'$ 并与 $T$ 复合，也化为 $T$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=110#L106)

### L114 TorsionCoeff.mulClass

记 Tate 模为 $T$。给定 $\xi\in\operatorname{Ext}^*(P,T)$ 与 $y\in\operatorname{Ext}^*(S,M)$，先用 $S\otimes\xi$，再用 $y\otimes T$，最后复合 $M$ 的 Tate 作用，得到从 $S\otimes P$ 到 $M$ 的总 Ext 类。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=115#L114)

### L117 TorsionCoeff.mulClass_naturality

把三个复合因子沿 $\varphi$ 限制，并把限制后的张量认作限制对象的张量。由 tateAction_comm 将系数方向的类 $T$ 越过 Tate 作用，再按结合律与 $y$ 的限制复合。所得正是用 $M'$ 的 mulClass。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=124#L117)

### L129 Theory.mulClass_congr_of_eq_on_zeros

exists_tensor_class 及其自然性把与 $\xi$ 的乘积写成先张量 $y$，再复合一个固定的类 $w$。令 $N=\mathbb Z[\mathrm{pt},J.\mathrm{topLocus}]$ 为此处的相对自由群，并把系数 $F$ 商到 $J.\mathrm{zerosCoeff}(F)$。商映射的核张量 $N$ 后局部为零：对纯张量，isLocallyEverything_ker_toZerosCoeff 给局部条件，要么核因子变为零，要么 $J$ 变成单位理想而相对生成元为零。纯张量的加法生成性、Zariski 下降和局部消失的消灭定理给该核的 Ext 消灭，因此 $w$ 可由商系数张量 $N$ 上的类拉回。在 $J=0$ 的对象上，$\ker(a-a')\to S'$ 逐对象双射；由 isCohomDense_botLocus，沿它拉回对商系数的总 Ext 单射。两种拉回在这个核上相同，因而在商系数中相同；张量再与表示 $w$ 的类复合，即得所求等式。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=146#L129)

### L150 projLineSetoid

令 $(u,v)$ 的行是 $(r,v)=(1+uv,v)$，满足 $r-uv=1$。关系由交叉乘积相等给出，具有自反、对称性。若第一个行与第二个行交叉乘积相等，第二个又与第三个相等，则第一个和第三个的行列式同时被第二行两个坐标消灭。以 $r-uv=1$ 消去这两个因子，得传递性。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=151#L150)

### L155 projLine

在每个环取 projLineSetoid 的商并提升类型层级。沿环同态逐坐标映射代表；环同态保交叉乘积的等式，故商映射定义良好。在代表上逐坐标核对恒等及复合。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=157#L155)

### L164 projLinePow

取指标集 $\iota$ 到 projLine 的函数作为各环上的点集。态射逐指标使用 projLine 的映射，函子公理由逐点的恒等及复合律得到。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source#L164)

### L168 testOfPoint

将测试范畴上的取环函子与点函子 $X$ 复合，取其元素范畴，再用 elementsProj 忘掉所选的点。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source#L168)

### L172 projLineAlong

在对象 $c$ 先取测试环 $g(c)$，再取 projLine 在该环的点集。态射由取环和 projLine 的映射复合。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source#L172)

### L176 projLine.unimodularRow

对商中的点选定一个代表 $(u,v)$，定义其齐次坐标行为 $(1+uv,v)$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source#L176)

### L180 projLine.exists_unit_smul_unimodularRow

设原代表为 $(u,v)$，选定代表为 $(u',v')$，令 $d=u-u'$。两者交叉乘积相同，故 $v-v'=dvv'$。于是 $1+dv$ 与 $1-dv'$ 的积为 $1$。又 $(1+dv)v'=v$，而 $(1+dv)(1+u'v')=1+uv$，所以以单位 $1+dv$ 缩放选定行即得原行。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=183#L180)

### L185 projLine.smul_unimodularRow_inj

等式两边先取交叉乘积并消去两个单位，得到选定代表等价，即 $q=q'$。于是 $(a-b)$ 同时消灭该点选定行的两个坐标；行满足 $(1+uv)-uv=1$，故 $a=b$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=188#L185)

### L192 projLine.rowUnit

对每个源点 $q$，沿 $f$ 映射其选定代表。由 exists_unit_smul_unimodularRow 选取使像行等于目标选定行之单位倍的单位，作为生成元 $[q]$ 的值，再自由延拓。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=193#L192)

### L195 projLine.unimodularRow_map

在自由生成元上展开 rowUnit，所得单位满足 L180 所选等式。沿 $f$ 的像代表定义的商点正是 $f(q)$，而 $f$ 保 $1$、加法和乘法，故得到所述行等式。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=197#L195)

### L199 projLine.add_rowUnit_eq

由 unimodularRow_map，左侧的像行为 $f(a)$ 乘转换单位再乘目标选定行。与假设中的 $b$ 倍比较，由 smul_unimodularRow_inj 识别两个单位。在加法记号的单位群中写作所求和式。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=201#L199)

### L204 projLine.affinePt

点 $(x:1)$ 取 $(x-1,1)$ 的类，因为其齐次坐标是 $(1+(x-1)\cdot1,1)=(x,1)$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source#L204)

### L206 projLine.map_affinePt

沿 $f$ 映射代表 $(x-1,1)$ 得 $(f(x)-1,1)$，使用 $f$ 保减法和 $1$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=207#L206)

### L209 projLine.isUnit_unimodularRow_affinePt_iff

L180 说明 $(x,1)$ 和所选行相差单位倍。取第一坐标，乘一个单位保持且反映可逆性。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=211#L209)

### L213 projLine.affinePt_injective

若两个仿射点相等，代表满足交叉乘积等式；它们的第二坐标都为 $1$，故第一坐标 $x,y$ 相等。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=214#L213)

### L216 projLine.affinePt_eq_map

用 $q$ 的选定代表作比较。假设 $f(r)=f(v)x$ 正是像行 $(f(r),f(v))$ 与 $(x,1)$ 的交叉乘积等式，故商中两点相等。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=217#L216)

### L219 projLine.isUnit_unimodularRow_map

取 unimodularRow_map 的第一坐标。左侧按假设为单位，等于转换单位乘目标第一坐标，故目标第一坐标为单位。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=220#L219)

### L224 projLine.affineChart

逐环取所选行第一坐标可逆的点。可逆性在环映射下保持，再用 isUnit_unimodularRow_map 传给像点的选定行，得到子函子。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=225#L224)

### L229 projLine.basePt

各对象取 affinePt $1$。由 map_affinePt 和映射保 $1$，这些点给出一条相容截面。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=230#L229)

### L234 projLine.cocycle

在态射 $f$ 上以 rowUnit 定义自由群到单位群的同态。依次沿两段态射映射选定行，由 unimodularRow_map 得两步缩放单位的乘积。add_rowUnit_eq 把该乘积认作复合态射的缩放单位，因而满足余循环等式。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=236#L234)

### L240 etaClass

取 projLine.cocycle 所给短正合扩张的一次 Ext 类，并作 Kummer 短正合列的扩张类的 Yoneda 复合。所得是从 $\mathbb Z[\mathbf P^1]$ 到 Tate 模的二次类。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=241#L240)

### L245 TorsionCoeff.etaTensor

对测试范畴上恒等函子的 etaClass 应用 exists_tensor_class，并选择它给出的张量类族及相容性。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=246#L245)

### L250 etaHomClass

将 etaTensor 的类族在范畴 $C$ 及 $g$ 上求值，给出各 $S$ 的张量二次类。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source#L250)

### L256 freeAbSectionMap

由截面 $q$ 得从单点函子到 $Y$ 的自然变换，再取自由阿贝尔群，把单点生成元送到 $[q(c)]$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source#L256)

### L258 map_restrictAlong_etaClass

展开 etaClass。限制保持余循环扩张、Kummer 序列及它们的 Yoneda 复合；对各对象和态射辨认限制后的序列，即得相等。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=260#L258)

### L262 map_etaClass_eq_zero_of_coboundary

在生成元 $[x]$ 上以 $(-u(c,x),b_c[x])$ 提升 $b$ 到余循环扩张的中项。假设的余边缘等式及 $b$ 的自然性正保证这两个分量组成自然变换。投影回自由群得 $b$；扩张类沿其中项的投影拉回为零，故与 Kummer 类的复合也拉回为零。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=266#L262)

### L268 comp_etaClass_eq_zero_of_isUnit

令 $u(c,x)$ 为 $b_c(x)$ 的选定行的第一坐标所给的单位。unimodularRow_map 的第一坐标等式连同 $b$ 的自然性，正给 L262 所需的余边缘公式。故 etaClass 沿 freeAb.map $b$ 的拉回为零，再把二次类写入总 Ext。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=272#L268)

### L277 exists_etaClass_supported_diagonal

令 $D_c$ 为 $q(c),q'(c)$ 选定行的行列式，令 $J_c=(D_c)$。映射到另一对象后，两个行各缩放一个单位，所以 $D_c$ 的像是两单位乘积乘 $D_d$，从而理想相容。若 $J_c=0$，则 $D_c=0$，两行给出同一点。若 $J_c$ 为单位理想，$D_c$ 是单位，其变换式给两截面余循环之和的余边缘公式。由 map_etaClass_eq_zero_of_coboundary，两截面拉回的和在这个子函子上限制为零。对相对自由群的短正合列用反变长正合列的二次正合性，选择所需的相对类 $\xi$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=291#L277)

### L295 TorsionCoeff.etaAt

沿 $M\otimes b$ 拉回 $M\otimes\eta$ 与 Tate 作用的复合，得到 $M$ 的二次自 Ext 类。它对 $b$ 可加，因为张量取点映射在第二个因子上线性，零次 Hom 类嵌入及 Yoneda 复合也保持相应的加法。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=298#L295)

### L300 TorsionCoeff.comp_etaAt

展开 etaAt 后，先由 etaTensor 的自然性移动 $y$ 越过张量陈类，再用 $y$ 对取点映射的自然性。借 Yoneda 结合律，结果是先取 $S'\otimes\eta$，再接 $y\otimes T$ 和 Tate 作用，最后沿 $S'\otimes b$ 拉回。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=303#L300)

### L305 TorsionCoeff.etaAt_naturality

用 comp_etaAt 展开右端，并用 tateAction_comm 将 $T$ 移过 Tate 作用。限制保持零次 Hom 类和复合，etaTensor 的限制相容性识别张量陈类。合并复合后得到左端。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=309#L305)

### L314 TorsionCoeff.mulClass_eq_comp_etaAt

以 comp_etaAt 展开右端，用 etaTensor 与 etaClass 的相容性及 L258 辨认其张量类。张量和复合的自然性使两边分别只通过沿 $\rho$ 拉回后的 $\xi$ 和沿 $b$ 拉回后的 etaClass 取乘积，故由 $e$ 相等。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=319#L314)

### L321 TorsionCoeff.comp_etaAt_basePt

basePt 的仿射参数为 $1$，由 L209 其选定行第一坐标可逆。沿这条截面拉回 etaClass 因 L268 为零。将 L314 用于零类与恒等映射，所求复合化为与零类的乘积，故为零。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=324#L321)

### L328 TorsionCoeff.cupClass

将系数限制到射影直线的元素范畴，在其重言点截面诱导的自由群映射上取 etaAt。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source#L328)

### L332 TorsionCoeff.lineBasis

以布尔指标取两个自 Ext 类。真指标给零次恒等类，假指标给二次的 cupClass，次数正为 $\operatorname{cond}(i,0,2)$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=333#L332)

### L337 TorsionCoeff.HasLineFormula

要求对每个源系数函子 $S$，lineBasis 的两个类满足 IsLerayHirschBasis。也就是由限制后的类及其与二次杯积类的复合给出的比较映射双射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source#L337)

### L339 TorsionCoeff.map_etaAt_onElements

在 etaAt_naturality 中令限制函子为 elementsProj $X$，系数取 M.onElements，并令 $T$ 是恒等 Hom 类。两侧的恒等复合约去，便得限制下的 etaAt 等式。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProjectiveLine%2FLineChernClass.lean&view=source&end=341#L339)
