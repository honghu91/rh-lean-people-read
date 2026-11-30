# Hodge 测试范畴、外代数系数与连接类

### L22 TotalH.extClass_sign_comm

对 Ext 次数作归纳。零次类由态射 $f$ 给出，自然性给出三项构成的短正合列态射，故扩张类的自然性正是所求等式。后继次数的类可写作次数 $a$ 的类后合一条短正合列 $T=(T_1\to T_2\to T_3)$ 的扩张类。由复合结合律，只须证明移动这个一次类时产生一个负号，再乘上已有的 $(-1)^a$。

为证明一次类的反交换，令 $\alpha:\Psi T_1\to\Xi T_2$ 为对角单态射，$Q=\operatorname{coker}\alpha$，$\pi_\alpha:\Xi T_2\to Q$ 为投影。将 $\Xi(T_1\to T_2)$ 及 $i_{T_2}$ 分别后合 $\pi_\alpha$，由相应短正合列诱导 $u:\Phi T_1\to Q$、$v:\Psi T_3\to Q$。扩张类的自然性把 $T_1$ 的行扩张以及 $\Psi T$ 的列扩张分别写为沿 $u,v$ 拉回同一条以 $\alpha$ 开头的扩张。沿 $v$ 推出 $T_3$ 的行，记推出为 $P$，两注入为 $j_Q,j_\Xi$，并记商上诱导的映射为 $c:\Phi T_3\to\operatorname{coker}(j_Q)$。

由推出关系，$j_Q\pi_\alpha-j_\Xi\Xi(T_2\to T_3)$ 消去 $\Psi T_2$，故经满射 $p_{T_2}$ 下降为 $b:\Phi T_2\to P$。用自然性和 $T$ 相邻箭头的复合为零，得到 $b$ 的左方块与 $u$ 交换。取商后差式的第一项消失，故右方块与 $-c$ 交换，两个方块都可在前合相应满射后验证。于是 $\Phi T$ 通过 $(u,b,-c)$ 映向推出的短正合列。再用扩张类自然性及 Yoneda 复合结合律，两条从 $\Phi T_3$ 到 $\Psi T_1$ 的二次复合只有 $c$ 与 $-c$ 的差别。代回归纳步，得到符号 $(-1)^{a+1}$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=41#L22)

### L45 abTensor_shortExact

在每个对象 $c$ 上求值仍短正合。张量保持后段正合和满射，由 lTensor_exact 和 lTensor_surjective 得出。由于商 $G(c)$ 平坦，lTensor_injective_of_exact_of_flat 还保证首箭头单射。用 shortExact_of_app 将逐点结论组装为函子短正合列。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=51#L45)

### L55 Gm

对交换环取其乘法幺半群的单位群，把群律加法记号化，并提升到所需的类型层级。环态射诱导单位群同态。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=56#L55)

### L58 Gm.ext

先用 ULift.ext_iff 去除类型提升，再用 Units.ext_iff，把单位相等化成底层环元素相等。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source#L58)

### L62 Cocycle

对每个 $f:c\to d$ 给加群同态 $D(f):F(c)\to G(d)$，并要求对 $g:d\to e$ 有 $D(gf)=G(g)D(f)+D(g)F(f)$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=65#L62)

### L69 Cocycle.extension

中间函子在 $c$ 取 $G(c)\times F(c)$，在 $f$ 上取 $(y,x)\mapsto (G(f)y+D(f)x,F(f)x)$。余循环规则在两个恒等箭头处给 $D(1)=0$，在任意复合处给函子律。两箭头分别为第一坐标的包含和第二坐标的投影，逐点检查自然性及零复合。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=72#L69)

### L74 Cocycle.shortExact_extension

逐点看是 $G(c)\hookrightarrow G(c)\times F(c)\twoheadrightarrow F(c)$。包含单射、投影满射，投影的核正是包含的像，由 shortExact_of_app 得结论。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=75#L74)

### L79 Cocycle.cohomClass

取 Cocycle.shortExact_extension 的 Yoneda 一次扩张类，再放入总 Ext 的一次分量。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=80#L79)

### L82 Cocycle.cohomClass_comp_eq_extClass

对中间函子取 $(y,x)\mapsto S.f_c(\beta_c y)+\sigma_c x$。$\sigma$ 的差值假设恰好是此箭头的自然性。左方块由包含直接计算，右方块由 $S.g_c\sigma_c=\alpha_c$ 及 $S.g_c S.f_c=0$。因此得到短正合列的态射，extClass_naturality 给出左端沿 $\beta$ 推出与右端沿 $\alpha$ 拉回相同。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=87#L82)

### L91 Cocycle.cohomClass_naturality

对 Cocycle.cohomClass_comp_eq_extClass 取 $\sigma_c(x)=(0,\alpha_c x)$，目标为 $D'$ 的短正合列。提升方块显然，其自然性差值由 $\alpha,\beta$ 交织两余循环的假设给出。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=94#L91)

### L96 Cocycle.map_cohomClass_restrict

限制函子后，扩张的中间项仍是逐点的积，余循环在 $f$ 处改为 $D(\phi(f))$，两箭头相同。用 map_extClass 传递扩张类。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=97#L96)

### L101 exteriorMap

沿 $a:T\to T'$ 给目标外代数限制标量。将 $x$ 送到 $\iota(m(x))$ 得 $T$-线性映射，且该像的平方为零，于是由 ExteriorAlgebra.lift 延拓为环映射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=102#L101)

### L104 exteriorMap_iota

用外代数延拓的生成元公式 lift_ι_apply，直接得到 $\iota(x)$ 被送到 $\iota(m(x))$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source#L104)

### L106 exteriorMap_smul

写 $r\cdot x$ 为标量像与 $x$ 的乘积。exteriorMap 是按 $a$ 限制标量的代数延拓，故标量像送到 $a(r)$ 的像，再用乘法性。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=107#L106)

### L112 exteriorMap_iotaMulti

把有序楔积写为生成元之积，对每个生成元应用 exteriorMap_iota，再用乘法性。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=113#L112)

### L115 类型类实例 L115

对象间的态射由代数映射 $a$ 和沿 $a$ 的半线性映射组成。恒等态射取两个恒等映射。复合取两部分的复合，半线性相容由两次使用标量公式得到。结合律与恒等律从两部分继承。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=119#L115)

### L125 HodgeTest.withIndex

给 $A$ 配上标准坐标模 $A^\iota$。代数映射 $f$ 在向量上逐坐标应用 $f$，其半线性、恒等和复合均可逐坐标验证。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=126#L125)

### L132 semilinearOfBasis

把第 $i$ 个坐标经 $a$ 送到 $T'$ 后乘 $v_i$，再对有限指标求和。每一项均沿 $a$ 半线性，其和因此也半线性。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=133#L132)

### L135 semilinearOfBasis_single

把第 $i$ 个标准基向量代入和式，其他项都为零，第 $i$ 项为 $a(1)v_i=v_i$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=136#L135)

### L139 HodgeTest.sqZeroExt

对 $(A,M)$ 取平方零代数 $A\oplus M$，对 $(f,u)$ 逐分量取 $(a,m)\mapsto(f(a),u(m))$。加法及单位直接保留，乘法用 $u$ 沿 $f$ 的半线性及 $M^2=0$ 验证。恒等和复合逐分量成立。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=141#L139)

### L144 exteriorAlg

对 $(A,M)$ 取 $\bigwedge_A M$，对态射使用 exteriorMap。exteriorMap_smul 在 $1$ 上表明结构标量相容，故所得是 $k$-代数映射。对单位、标量和生成元检验恒等与复合，再由外代数生成性得到函子律。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=147#L144)

### L151 hodgeCoeff

将 exteriorAlg 的值先看作 $k$-模，再取底层阿贝尔群及所需类型提升，得到 Hodge 系数函子。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source#L151)

### L155 CategoryTheory.Functor.mulPairing

在每个对象上，由代数乘法的 $\mathbf Z$-双线性，从张量积诱导乘法箭头。用 addCommGrp_tensor_hom_ext 将自然性化为纯张量，恰为代数态射保持乘法。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=157#L155)

### L161 HodgeTest.formBasis

从 $A^\iota$ 的标准基取各个有序子集所对应的楔积。basisFun 的 ExteriorAlgebra 构造给出全外代数的基。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=162#L161)

### L167 exteriorMap_formBasis

把基元素按其子集的递增枚举写成楔积，用 exteriorMap_iotaMulti 逐项将基向量送到 $j$ 对应的基向量。由于 $j$ 保序，所获序列就是 $s.map(j)$ 的递增枚举，无额外符号。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=169#L167)

### L171 HodgeTest.repr_withIndex_map

将 $x$ 按 formBasis 展开。withIndex 的态射逐坐标应用 $f$，所以标准基指标不变。由 exteriorMap_formBasis 及半线性，每个展开系数只需应用 $f$，取第 $s$ 个即得结论。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=173#L171)

### L177 HodgeTest.baseProj

从平方零扩张取第一坐标。平方零代数的乘法第一坐标是原环乘法，故这是 $k$-代数态射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=178#L177)

### L180 HodgeTest.hom_ext

先用两态射的基环部分相等统一半线性所沿的环映射。余下的映射在标准基上相等，由 basisFun.ext 得到全体相等，故两对态射相等。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=181#L180)

### L185 HodgeH

源系数为 $(A,M)\mapsto N(A\oplus M)$，目标系数为 hodgeCoeff。在 Hodge 测试范畴的函子范畴中取这两者间的第 $q$ 次 Ext。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source#L185)

### L188 HodgeH.map

将 $\alpha:N'\to N$ 前合平方零扩张函子。由 Ext 第一变量的反变性 H.mapₗ，它诱导 $k$-线性映射 $H^q(N)\to H^q(N')$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=189#L188)

### L193 HodgeTest.scaleModule

在每个测试上基环用恒等，模乘 $t$。自然性可用 hom_ext 在基环和标准基上检查，后者由半线性映射与来自 $k$ 的标量相容。再以后合 $F$ 得其上的自然自变换。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=195#L193)

### L199 HodgeH.scale

在平方零扩张后合 $N$ 的函子上使用 scaleModule，取它在 Ext 第一变量诱导的加法自同态。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=200#L199)

### L202 HodgeTest.existsUnique_lift_away

将 $A\to B$ 视作在 $g$ 处的局部化。由 $\phi(g)$ 可逆，Away.liftAlgHom 给基环映射的唯一延拓。将第 $i$ 个基向量送到 $\phi$ 的模部分在该向量上的值，用 semilinearOfBasis 得到所需半线性延拓。withIndex 的箭头保留标准基，故前合后还原 $\phi$。若有另一延拓，基环部分由局部化唯一，模部分在标准基上相同，再用 hom_ext。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=209#L202)

### L213 HodgeTest.baseComparison

把测试及其态射从 $k$ 限制到 $E$，保留各自的代数、指标及半线性映射。外代数仍取在同一个底代数 $A$ 上，故系数比较逐点是恒等。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=214#L213)

### L218 HodgeH.baseChange

使用 baseComparison 的上同调拉回。限制标量与平方零扩张的底层代数相同，所以源系数间的比较是后合 $N$ 的恒等自然变换。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=220#L218)

### L222 HodgeH.baseChange_map

应用 Comparison.map_pull_eq_pull_map。系数比较方块交换，因为限制标量与平方零扩张的识别是恒等，剩余箭头均由 $\alpha$ 逐点给出。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=224#L222)

### L229 EtaleChart.exists_univPoint

设图册环为 $R$，坐标为 $x_i$。投影 $R\oplus R^q\to R$ 满射且核平方为零。对基环恒等及指定的坐标提升 $(x_i,e_i)$ 用 etale_polyEval_iff，得截面 $u$。对任意测试 $(A,M)$，态射 $(f,v)$ 给出 $u$ 后合平方零扩张态射。反向对 $s:R\to A\oplus M$，取第一部分 $f=\operatorname{pr}_A s$，并令 $v(e_i)$ 为 $s(x_i)$ 的第二坐标。semilinearOfBasis 给出 $v$。在原态射上往返，由截面性质和坐标公式，基环与各基向量还原，故用 hom_ext。在 $s$ 上往返，两映射提升同一基环映射且各坐标的像相同，由 étale 的唯一提升相等。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=237#L229)

### L239 类型类实例 L239

每个值（含类型提升）是 $E$-向量空间，所以在 $E$ 上平坦。特征零域 $E$ 在 $\mathbf Z$ 上平坦，用 Module.Flat.trans 得到每个值在 $\mathbf Z$ 上平坦。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean&view=source&end=240#L239)
