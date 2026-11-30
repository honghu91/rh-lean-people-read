# 等秩积分的常值性与周期交换

在高秩模型中，先计算标准有限数据对应的轨道项。再比较两侧的中心系数，将一条无穷位周期恒等式提升为标准相配数据的 theta 交换。[双曲平面的后续下降](/proof/notes?file=src%2FNew%2FExchange%2FEqualRankValue.lean#l44-exists_stdexchange_removing_planes)

[自守函数的常值判据](/proof/notes?file=src%2FLib%2FSiegelWeil%2FStrongApproximation%2FEqualRankConstant.lean#l21-isautfunctionapply_eq_apply_one) · [由中心系数推出标准数据消失](/proof/notes?file=src%2FNew%2FExchange%2FStandardCoefficients.lean#l18-isequivariantliftapply_stdcoldatum_eq_zero) · [不匹配符号下的消失](/proof/notes?file=src%2FNew%2FExchange%2FNonnegativeVanishing.lean#l21-centrecoeff_eq_zero_of_not_negative)

### L21 thetaOnRealData

固定有限向量 $F$、一对群点 $p$ 和阿代尔矩阵 $x$。将实向量 $v$ 与 $F$ 合成完整 Weil 向量，依次施加 $p$ 的 Weil 作用和 $x$ 的 Heisenberg 平移，再取 theta 和。这个过程对 $v$ 线性，定义 $\operatorname{thetaOnRealData}$。[Lean 源码 · 线性复合](/?file=src%2FNew%2FExchange%2FLowRankIdentity.lean&view=source&end=22#L19)

### L27 thetaTerm_stdDatum_spec

设 $X$ 适配地分裂到 $W_1$，标准有限行数据在整矩阵 $y$ 上为 $\varepsilon\,\chi^{-1}(\det(y[K,I]N))$，其中角色在非整单位处延零。若数据在某个矩阵处非零，则 $y[K,I]N$ 整可逆。其整逆提供轨道展开所需的左逆，由此可用快速衰减的实数据证明各项可积。[Lean 源码 · 验证轨道项可积的支撑条件](/?file=src%2FNew%2FExchange%2FLowRankIdentity.lean&view=source&end=57#L24)

在源抛物元 $n(c,z)m(q,g)$ 处，把幺幂作用和 Levi 作用分别移到混合模型零项。对有理索引 $x$，前者给中心角色在 $\tfrac12\operatorname{tr}(z(x^*J_V x))$ 上的值，后者给空间角色 $\gamma_{\mathrm{space}}(\det q)^{-1}$ 和因子 $|\det q|_{\mathbb A}^{a/2}$，其中 $a=\operatorname{rk}V$。令 $x'=V.x^{-1}x$，写 $x'q=\mathrm{scaleIdele}\cdot Y$。在目标点 $k$ 处，若 $k^{-1}Y$ 的有限部分不整，有限切片为零。若整，有限切片由把该矩阵的剩余读数拼入原行数据得到，实切片则为 $\operatorname{slice}_D(k^{-1}Y)v$。将这两个切片代入 L21，乘上上述因子及真空归一化，即得轨道项公式。[Lean 源码 · 幺幂、Levi 与数据切片](/?file=src%2FNew%2FExchange%2FLowRankIdentity.lean&view=source&end=61#L30)

进一步，若所有非零实切片的 Gram 型都由符号 $t'$ 表示，则 Gram 型 $T$ 不可由 $t'$ 表示时对应中心系数为零。因为该中心系数的轨道和只含 $x^*J_V x=T$ 的索引，目标点的酉作用保持 Gram 型，Levi 的可逆基变换保持可表示性。因此这些索引都使实切片为零。[Lean 源码 · 消去不匹配符号的中心系数](/?file=src%2FNew%2FExchange%2FLowRankIdentity.lean&view=source&end=49#L38)

[Lean 源码](/?file=src%2FNew%2FExchange%2FLowRankIdentity.lean&view=source&end=61#L27)

### L65 thetaOnRealData_boxProd_eq_mul

把目标拆成 $V'\oplus W_1$，有限向量和实向量各自同时取张量积。参数取 $(c;0)$，所以 Heisenberg 作用只在第一份数据上非平凡。Weil 作用和 theta 求和都按目标直和分解。因此整项等于 $V'$ 的带 $c$ 平移项乘 $W_1$ 上的等秩 theta 核。[Lean 源码 · 分解 Weil 数据与 theta 和](/?file=src%2FNew%2FExchange%2FLowRankIdentity.lean&view=source&end=71#L63)

### L75 thetaLarge_eq_apply_one_of_even_rank

设 $X$ 偶秩，沿一个各向同性直线有适配分裂，$v$ 快速衰减。使用标准行列式数据。把它与秩零一侧的标准数据配对，在等变差定理中令第二项的系数为零。于是大侧等秩 theta 积分是自守函数，并满足分裂支撑内的平移律和支撑外的整层不变性。秩零一侧只有一个列矩阵，局部作用和角色都平凡，故也得到分裂支撑内的不变性。

如果函数在幺幂根基下不变，则其在 Levi 上等于自身的源常数项。标准数据的大侧常数项公式允许等秩时任意改变秩一 Levi 的 torus 参数，并给出与该参数无关的值。由秩一直线分裂上的强逼近常值判据，该函数处处等于在单位元处的值。[强逼近常值判据](/proof/notes?file=src%2FLib%2FSiegelWeil%2FStrongApproximation%2FEqualRankConstant.lean#l21-isautfunctionapply_eq_apply_one) · [Lean 源码 · 检查等变律与 Levi 参数](/?file=src%2FNew%2FExchange%2FLowRankIdentity.lean&view=source&end=86#L73)

### L90 equalRankThetaRatio

在同一个空间 $V$ 的等秩 theta 积分中，用标准行列式有限数据和实向量 $v$，记单位元处的值为 $\lambda(v)$。定义归一化比值为 $|\lambda(v)|^2/\Pi(\lfloor\operatorname{rk}V/2\rfloor)$，其中 $\Pi$ 是允许整数指标的 $L$ 值积。[整数指标的 $L$ 值积](/proof/notes?file=src%2FLib%2FSiegelWeil%2FTower%2FLargeSideConstantTerm.lean#l29-lvalueprodint) · [Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FLowRankIdentity.lean&view=source&end=91#L88)

### L96 StdExchange

两边的实数据均须快速衰减。对每个给定权的分裂驯角色，要求存在比例 $c$，使所有标准行、列配对都满足大侧积分等于 $c$ 倍小侧积分。再要求存在对角色统一的常数 $C$，使

$$
C|c|^2=\Pi(\operatorname{rk}V-\lfloor\operatorname{rk}X/2\rfloor)\ell(\nu).
$$

这就是标准数据版本的交换关系。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FLowRankIdentity.lean&view=source&end=99#L93)

### L111 stdExchange_of_periods

设 $X$ 适配地分裂到 $W_1$，$W_1$ 偶秩并另有一条适配的直线分裂。比较空间是 $V'\oplus W_1$ 与 $V'$。给定两份快速衰减数据。假设在相应的实切片上，沿 $U(W_1)$ 的周期等于较小切片乘 $\rho(h)l(\nu)$ 和规定的 Levi 角色因子，其中 $\rho\ge0$ 且在单位元附近非零。此外，假设实切片满足指定的 Gram 型支撑条件，或满足源码中的负定符号与权条件。

用 $\rho$ 对两个阶段的商积分作归一化，得到与角色无关的常数 $R$。用 $\kappa$ 表示两侧真空因子的比乘固定 idèle 范数幂。对每个角色取

$$
c=R\kappa\,\varepsilon\,\nu^{\mathrm{bc}}(a)\,l(\nu),
$$

其中 $\varepsilon$ 来自整标架，$a$ 来自较小比较空间的框架行列式。$\varepsilon$ 和 $\nu^{\mathrm{bc}}(a)$ 的模是 $1$。因此乘 $|R\kappa|^{-2}$ 后有 $|l(\nu)|^2$。这里 $\operatorname{rk}(V'\oplus W_1)-\operatorname{rk}X/2=\operatorname{rk}W_1/2$，所以这正是 L96 取 $\ell=|l|^2/\Pi(\operatorname{rk}W_1/2)$ 所需的比例式。[Lean 源码 · 选择常数并构造等变差](/?file=src%2FNew%2FExchange%2FLowRankIdentity.lean&view=source&end=142#L122)

**比较指定中心系数。** 将两条路线的差写作 $\mathcal D$。标准数据的消失判据将 $\mathcal D\Psi=0$ 归结为匹配的可积轨道和不匹配 Gram 型的中心系数。对匹配轨道，L27 给两侧切片。中心系数展开为稳定子上的周期，大侧的稳定子来自 $U(W_1)$，小侧的稳定子平凡。将大侧额外的商积分改用 $\rho$ 归一化，然后代入假设的实周期恒等式。有限极大紧子群固定标准行数据；拼接矩阵的分块行列式把两处的逆角色分离。用驯角色基变换在整单位上的等式，可将两侧角色连同 Levi 因子化成上面选择的 $c$，所以这些中心系数相同。[标准数据的中心系数判据](/proof/notes?file=src%2FNew%2FExchange%2FStandardCoefficients.lean#l18-isequivariantliftapply_stdcoldatum_eq_zero) · [Lean 源码 · 稳定子周期与有限角色相消](/?file=src%2FNew%2FExchange%2FLowRankIdentity.lean&view=source&end=193#L143)

若轨道无法满足相应的整局部位置，则大侧切片的整性也不可能成立，因为该整性和局部正交框架的 Witt 变换会给出所需位置。对不匹配的 Gram 型，小侧由 L27 消失。大侧在实切片支撑条件下同样由 L27 消失，在负定符号分支则用无穷位圆群权的消失判据。至此指定的中心系数全部相消，故 $\mathcal D$ 消去每个标准列数据，得到 L96 的交换关系。[Lean 源码 · 整局部位置的检验](/?file=src%2FNew%2FExchange%2FLowRankIdentity.lean&view=source&end=201#L194) · [非负型的权消失判据](/proof/notes?file=src%2FNew%2FExchange%2FNonnegativeVanishing.lean#l21-centrecoeff_eq_zero_of_not_negative) · [Lean 源码 · 合并两个消失分支](/?file=src%2FNew%2FExchange%2FLowRankIdentity.lean&view=source&end=205#L202)

[Lean 源码](/?file=src%2FNew%2FExchange%2FLowRankIdentity.lean&view=source&end=205#L111)
