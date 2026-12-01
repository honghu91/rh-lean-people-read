# 真空系数的再生空间与 Heisenberg 表示

设 $W$ 为加法群，$\beta$ 为 Heisenberg 字符，$e$ 为相对于 Haar 测度 $\mu$ 的真空函数。它满足 $e(0)=1$、实偶性和扭卷积再生等式。 [真空函数的公理](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean#l322-heisenbergisvacuum)

### L24 Heisenberg.IsVacuum.integrable_mul_kernel

固定 $x$。核 $y\mapsto\beta(y,x)e(x-y)$ 连续且模长至多 $1$，因为字符为单位模、真空模长至多 $1$。故乘可积函数 $f(y)$ 后，被积函数由 $|f|$ 控制而可积。 [Lean 源码 · 用真空核的模长界传递可积性](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=25#L23)

### L29 Heisenberg.IsVacuum.modelSubmodule

考虑所有可积且逐点满足

$$
v(x)=\int_W v(y)\beta(y,x)e(x-y)\,d\mu(y)
$$

的函数。零函数满足此式。前一条保证各核积分可用线性性计算，因此该条件在加法与复数乘法下封闭，得到复向量子空间。 [Lean 源码 · 验证再生恒等式在复线性运算下封闭](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=31#L27)

### L35 Heisenberg.IsVacuum.Model

把上述再生子空间作为模型的底层类型。一个元素由可积函数及其逐点再生条件的证明组成。 [Lean 源码](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source#L35)

### L37 Heisenberg.派生实例 L37

再生子空间已是复线性子空间。因此模型类型继承这个子空间的逐点加法、加法逆元、零和复标量乘法。群律和模公理由函数空间中的相应等式逐点成立。 [Lean 源码](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source#L37)

### L39 模型向量的函数求值

模型数据的底层对象是函数。对模型向量求坐标值时，直接用其底层函数求值。 [Lean 源码 · 提供从模型向量到底层函数的求值](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source#L39)

### L42 Heisenberg.IsVacuum.toL1

将一个模型函数送到它在 $L^1(W,\mu)$ 中的几乎处处等价类。底层函数可积，所以映射有定义，且取等价类与线性运算相容。 [Lean 源码 · 用可积性构造线性 $L^1$ 映射](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=42#L41)

### L44 模型的范数加法群

若两个模型向量在 $L^1$ 中相等，底层函数几乎处处相等。对任意固定 $x$，分别代入再生式，两个核积分相等，所以两函数在 $x$ 也相等。故到 $L^1$ 的映射单射，其范数可拉回到模型，得到赋范加法群。 [Lean 源码 · 用逐点再生从几乎处处相等推出模型相等](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=45#L44)

### L47 模型的复赋范空间

到 $L^1$ 的映射线性，模型范数由它拉回。$L^1$ 的复数乘法范数公理随之成立，得到复赋范空间。 [Lean 源码 · 沿线性映射继承复范数结构](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source#L47)

### L57 Heisenberg.IsVacuum.add_apply

模型加法来自函数加法，因此 $(v+w)(x)=v(x)+w(x)$。 [Lean 源码 · 展开逐点加法](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source#L57)

### L59 Heisenberg.IsVacuum.smul_apply

模型的数乘来自逐点数乘，因此 $(c v)(x)=c\,v(x)$。 [Lean 源码 · 展开逐点数乘](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source#L59)

### L61 Heisenberg.IsVacuum.zero_apply

模型中的零是零函数，所以每个坐标值都为零。 [Lean 源码 · 展开零向量的底层函数](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source#L61)

### L63 Heisenberg.IsVacuum.ext

模型元素由底层函数决定。若两向量在每个坐标取值相同，则底层函数相等，从而两向量相等。 [Lean 源码 · 函数外延性给出模型外延性](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source#L63)

### L65 Heisenberg.IsVacuum.norm_eq

模型范数取自底层函数的 $L^1$ 类，因而 $\|v\|=\int|v(x)|\,d\mu(x)$。 [Lean 源码 · 使用 $L^1$ 范数的积分表达式](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source#L65)

### L70 Heisenberg.IsVacuum.norm_apply_le

将 $v(x)$ 写成再生积分。核的模长至多 $1$，故 $|v(x)|\le\int|v(y)|\,d\mu(y)=\|v\|$。这个界对 $x$ 一致。 [Lean 源码 · 在再生式中取绝对值并估计核](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=71#L69)

### L77 Heisenberg.IsVacuum.continuous

再生式的被积函数对 $x$ 连续，且模长由同一个可积函数 $|v(y)|$ 控制。控制收敛说明再生积分对 $x$ 连续，因而模型函数本身连续。 [Lean 源码 · 对再生核使用控制收敛](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=78#L77)

### L82 Heisenberg.IsVacuum.heisRep

定义 $(\varrho(y)v)(x)=\beta(y,x)v(x-y)$。Haar 平移不变性与字符单位模说明它保 $L^1$ 范数。对它计算再生积分，把积分变量换成 $z+y$，利用字符双线性将结果化成 $\beta(y,x)$ 乘 $v$ 在 $x-y$ 处的再生积分。故结果仍属于模型。展开两次作用时有 $\beta(y,x)\beta(y',x-y)=\beta(y,y')\beta(y+y',x)$，于是得到 Heisenberg 乘法律。

为证明关于 $y$ 的强连续性，固定 $a$ 与 $v$。在每个坐标 $x$，$\varrho(y)v(x)$ 随 $y$ 连续。被积函数

$$
|\varrho(y)v(x)|-|\varrho(y)v(x)-\varrho(a)v(x)|
$$

的绝对值至多 $|\varrho(a)v(x)|$，后者可积。令 $y\to a$，控制收敛给出其积分趋于 $\|v\|$。由于第一项的积分恒等于 $\|v\|$，故 $\|\varrho(y)v-\varrho(a)v\|\to0$。每个算子都保范，由三角不等式再得到 $(y,v)$ 联合连续。因此得到模型的 Heisenberg 表示。 [Lean 源码 · 保持再生式和范数，验证乘法与强连续性](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=96#L80)

### L100 Heisenberg.IsVacuum.heisOp

给定参数 $x$，取刚构造的表示在 $x$ 处的有界线性算子，记为 $\varrho(x)$。 [Lean 源码 · 取 Heisenberg 表示的算子值](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=100#L98)

### L103 Heisenberg.IsVacuum.vacElem

真空 $e$ 按假设可积。真空的扭卷积恒等式在平移量 $y$ 取零时变为 $e$ 的再生式，因为 $e(0)=1$。所以 $e$ 本身是模型中的向量。 [Lean 源码 · 取零平移的真空卷积恒等式](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=103#L102)

### L105 Heisenberg.IsVacuum.modelEval

在固定点 $x$ 求值对模型向量线性，且由 $|v(x)|\le\|v\|$，算子范数至多 $1$。所以点求值为连续线性泛函。 [Lean 源码 · 用一致点值界构造连续求值](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source#L105)

### L110 Heisenberg.IsVacuum.kernelIntegral

设 $\sigma:\mathbb C\to\mathbb C$ 是保范环同态，$K(y)$ 连续地作用在每个输入向量上，并有 $\|K(y)x\|\le\|x\|$。对每个 $v,x$，向量值被积函数 $\sigma(v(y))K(y)x$ 强可测，其范数由 $|v(y)|\|x\|$ 控制。积分因而存在，对 $v$ 是 $\sigma$ 半线性的，对 $x$ 线性。积分范数至多 $\|v\|\|x\|$，给出有界的半线性算子值映射。 [Lean 源码 · 证明积分存在和两个变量的有界半线性](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=116#L107)

### L120 Heisenberg.IsVacuum.modelInner

在核积分中取 $\sigma$ 为复共轭、$K(y)$ 为点求值。点求值连续且范数至多 $1$，故得到第一变量共轭线性、第二变量线性的有界形式

$$
\langle v,w\rangle=\int_W\overline{v(y)}\,w(y)\,d\mu(y).
$$

[Lean 源码 · 将共轭与点求值代入核积分构造](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=121#L118)

### L123 Heisenberg.IsVacuum.valueAt_apply

模型求值算子应用于 $v$ 就是取底层函数在该点的值 $v(x)$。 [Lean 源码 · 展开连续求值算子的作用](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source#L123)

### L125 Heisenberg.IsVacuum.vacElem_apply

真空模型向量的底层函数就是 $e$，所以在 $x$ 的值为 $e(x)$。 [Lean 源码 · 计算真空向量的点值](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source#L125)

### L129 Heisenberg.IsVacuum.heisOp_apply

按表示的定义，$\varrho(y)v$ 在 $x$ 处的值为 $\beta(y,x)v(x-y)$。 [Lean 源码 · 展开模型 Heisenberg 算子的点态作用](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source#L129)

### L134 Heisenberg.IsVacuum.integrable_norm_sq

因 $|v(x)|\le\|v\|$，有 $|v(x)|^2\le\|v\||v(x)|$。右侧可积，左侧连续可测，所以平方也可积。 [Lean 源码 · 用点值一致界控制范数平方](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=135#L133)

### L138 Heisenberg.IsVacuum.modelInner_apply

展开定义中的核积分，就得到 $\int \overline{v(x)}w(x)\,d\mu(x)$。 [Lean 源码 · 展开模型内积的被积函数](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=138#L137)

### L141 Heisenberg.IsVacuum.conj_modelInner

复共轭可移入积分。它把 $\overline v w$ 变成 $\overline w v$，所以 $\overline{\langle v,w\rangle}=\langle w,v\rangle$。 [Lean 源码 · 将复共轭移入积分并交换乘积次序](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=142#L140)

### L144 Heisenberg.IsVacuum.modelInner_heisOp

对两个输入都施加 $\varrho(x)$，被积乘积中的字符与其共轭相消。所余只是对同一个函数平移 $x$，其 Haar 积分不变，故内积保持。 [Lean 源码 · 消掉单位模字符后作 Haar 平移换元](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=145#L144)

### L149 Heisenberg.IsVacuum.modelInner_heisOp_vacElem

$\varrho(x)e$ 在 $y$ 的值为 $\beta(x,y)e(y-x)$。取共轭后用 $e$ 实偶与 $\overline{\beta(x,y)}=\beta(y,x)$，得 $\beta(y,x)e(x-y)$，即点 $x$ 的再生核。因此 $\langle\varrho(x)e,v\rangle=v(x)$。 [Lean 源码 · 将真空平移的共轭识别为再生核](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=150#L147)

### L153 Heisenberg.IsVacuum.modelInner_self

令第二变量也为 $v$，则 $\overline v v=|v|^2$，得到自内积是范数平方的积分。 [Lean 源码 · 将自内积化为非负积分](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=153#L152)

### L156 Heisenberg.IsVacuum.eq_zero_of_modelInner_self

若自内积为零，非负可积函数 $|v|^2$ 的积分为零，所以 $v$ 几乎处处为零。这使模型的 $L^1$ 范数为零，故模型向量 $v=0$。 [Lean 源码 · 从平方积分为零推出 $L^1$ 范数为零](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=158#L155)

### L162 模型完备性

取范数可和的模型向量列 $u_j$。点值界给出绝对且一致收敛的函数和 $v(x)=\sum_j u_j(x)$。由于每项的 $L^1$ 范数可和，函数和可积，部分和也在 $L^1$ 范数下收敛到 $v$。对每个 $x$，用真空核统一有界性使核积分和可和，再逐项应用 $u_j$ 的再生式。所得恰是 $v(x)$，因此极限仍位于模型中。每个绝对可和级数都在模型中收敛，故赋范模型完备。 [Lean 源码 · 交换可和级数与再生积分，验证极限仍在模型内](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=169#L162)

### L176 Heisenberg.Rep.integrated

若 $R$ 是 Banach 空间 $X$ 上的 Heisenberg 表示，对 $v$ 和 $f$ 定义 $v\otimes_R f=\int v(y)R(y)f\,d\mu(y)$。其算子核是强连续的等距族，满足核积分的条件，故得到有界的双线性映射。 [Lean 源码 · 对任意 Heisenberg 表示应用有界核积分](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=176#L174)

### L179 Heisenberg.Rep.integrated_apply

按定义求值 $v\otimes_R f$，展开核积分即得到向量值积分 $\int v(y)R(y)f\,d\mu(y)$。 [Lean 源码 · 展开 Heisenberg 积分作用](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=179#L178)

### L182 Heisenberg.Rep.map_integrated_eq_integral

被积向量的范数等于 $|v(y)|\|f\|$，故可积。连续线性算子 $T$ 与 Bochner 积分交换，并且可提出标量 $v(y)$，所以 $T(v\otimes_R f)=\int v(y)T(R(y)f)\,d\mu(y)$。 [Lean 源码 · 用可积性把有界算子移入积分](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=183#L181)

### L185 Heisenberg.Rep.integrated_heisOp

把 $\varrho(x)v$ 的点态公式代入积分，再换元 $y=x+z$。所得被积向量为 $v(z)\beta(x,z)R(x+z)f$，由表示的乘法式等于 $v(z)R(x)R(z)f$。将 $R(x)$ 提出积分，给出 $\varrho(x)v\otimes_R f=R(x)(v\otimes_R f)$。 [Lean 源码 · 平移积分变量并识别表示乘法](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=186#L185)

### L189 Heisenberg.Rep.map_integrated

若 $T R(y)=R'(y)T$，将 $T$ 移入积分后对每项使用此等变式，结果即 $v\otimes_{R'}(Tf)$。 [Lean 源码 · 在被积项上应用等变性](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=190#L188)

### L195 Heisenberg.IsVacuum.integrated_apply_eq_integral

在有界算子移入积分的公式中取 $T$ 为点 $x$ 的模型求值。便有 $(v\otimes_R w)(x)=\int v(y)(R(y)w)(x)\,d\mu(y)$。 [Lean 源码 · 将点求值移入模型积分](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=196#L194)

### L198 Heisenberg.IsVacuum.integrated_vacElem

取模型本身的 Heisenberg 表示，并取第二因子为真空 $e$。在 $x$ 求值时，被积函数即为 $v(y)\beta(y,x)e(x-y)$。再生式令该积分等于 $v(x)$，故 $v\otimes e=v$。 [Lean 源码 · 逐点代入模型的再生恒等式](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=199#L198)

### L203 Heisenberg.IsVacuum.map_eq_integral

将 $v$ 写成 $v\otimes e$，再把有界线性算子 $T$ 移入这个积分，得到 $Tv=\int v(y)T(\varrho(y)e)\,d\mu(y)$。 [Lean 源码 · 用真空再生式把任意向量写成真空平移积分](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=204#L201)

### L208 Heisenberg.IsVacuum.hom_ext

设两个有界线性算子在每个 $\varrho(y)e$ 上相等。对任意模型向量应用上一条，两算子的积分表达式逐点相同，故结果相等。由算子外延性得到两算子相等。 [Lean 源码 · 用真空平移的再生积分确定算子](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=209#L206)

### L213 Heisenberg.IsVacuum.integrated_eq_smul

要证明模型内的 $v\otimes w=w(0)v$，两侧均关于 $v,w$ 连续双线性。由真空平移决定算子的引理，可取 $v=\varrho(a)e$、$w=\varrho(b)e$。再用积分的 Heisenberg 等变性，把第一因子的 $\varrho(a)$ 提到积分之外。对剩下的 $e\otimes\varrho(b)e$，在 $x$ 点求值为

$$
\int e(y)\beta(y,b)\beta(y+b,x)e(x-y-b)\,d\mu(y)
=e(b)e(x),
$$

其中等式是真空的扭卷积公理。由于 $(\varrho(b)e)(0)=e(-b)=e(b)$，这给出所需的 $w(0)$ 因子。随后由连续双线性延拓到全部模型向量。 [Lean 源码 · 在两组真空平移上核对秩一积分](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=215#L211)

### L220 Heisenberg.IsVacuum.exists_lift

设 $K:W\to X$ 连续且有界，定义 $Lv=\int v(y)K(y)\,d\mu(y)$。因为 $v$ 可积，积分存在且范数至多 $\sup\|K\|\|v\|$，故 $L$ 是有界线性算子。若 $M,N$ 满足 $M K(y)=N\varrho(y)e$，把 $M$ 移入积分并替换每项，再用真空再生公式，即得 $M L v=Nv$。 [Lean 源码 · 构造强积分并验证复合条件](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=224#L217)

### L229 Heisenberg.IsVacuum.integral_form_eq_mul_modelInner

设每个 $B_z$ 都是有界半双线性形式，第一变量共轭线性。令 $B(v,w)=\int B_z(v,w)\,d\nu(z)$，假设每对向量的被积函数都可积，且 $B$ 在同时对两变量施加 Heisenberg 位移时不变。固定任一变量，对另一变量应用 Banach 空间上的强积分引理。固定第二变量时可先取复共轭再作强积分。由此知积分所得的形式在每一变量分别连续，故可以将其移过真空积分。用 $e\otimes w=w(0)e$ 得到

$$
w(0)B(e,e)=\int e(x) B(e,\varrho(x)w)\,d\mu(x).
$$

由不变性，被积内积为 $B(\varrho(-x)e,w)$。用 $x\mapsto -x$ 换元，且 $e$ 实偶，右侧变为 $B(e\otimes e,w)=B(e,w)$。因此 $B(e,w)=B(e,e)w(0)$。再由不变性，

$$
B(\varrho(y)e,w)=B(e,\varrho(-y)w)
=B(e,e)w(y)
=B(e,e)\langle\varrho(y)e,w\rangle .
$$

真空平移决定连续泛函，故 $B(v,w)=B(e,e)\langle v,w\rangle$ 对所有 $v,w$ 成立。 [有界算子族的强积分公式](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean#l74-strongintegral_apply) · [Lean 源码 · 用秩一积分及平移不变性确定积分形式](/?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean&view=source&end=239#L226)
