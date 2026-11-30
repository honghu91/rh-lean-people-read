# 射流配对与 Weyl 格

### L24 borelMul

对入口 $(a,j)$ 取行 $a$ 的颜色 $c(a)$，把该行第 $i$ 个系数乘上相应上三角阵的 $(i,j)$ 项，再对 $0\le i\le j$ 求和。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L24)

### L28 diagramWeight

每组颜色 $\tau$、高度 $h<N_\tau$ 的列给前 $h$ 个位置各增加 $\kappa_\tau(h)$。把这些有限支撑函数相加，在位置 $(\tau,i)$ 得 $\sum_{i<h<N_\tau}\kappa_\tau(h)$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L28)

### L33 MatrixPoly

以所有行 $a$ 与自然数列 $i$ 的对 $(a,i)$ 为变量指标，取系数环为 $R$ 的多元多项式环。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L33)

### L37 Tableau

对每一高度 $h<N$ 及每个编号 $j<k(h)$，指定从 $\mathrm{Fin}(h)$ 到行集合的函数。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L37)

### L43 jet

对单项式 $X^\alpha$，指定泛函 $F\mapsto(\prod_i\alpha_i!) [X^\alpha]F$。按单项式基线性延拓，得到多项式与形式幂级数的双线性配对。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=44#L43)

### L48 fockPairing

将第二变量的多项式经自然嵌入视作幂级数，再用 jet，得到两个多项式的 Fischer 配对。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=49#L48)

### L53 minor

将元组 $I$ 给出的各行和最前面的 $h$ 列取为方阵，在多项式环内求其行列式。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L53)

### L57 nabla

一侧对 $f$ 作通用上三角替换，另一侧用原变量评价并乘上权重 $l$ 给出的对角字符。两侧均为 $R$-线性映射，其相等轨迹就是所定义的子模。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=58#L57)

### L62 tableauPoly

对每个高度和列编号，将该列的填数经 $e$ 取为行，再取对应的 minor，最后把所有列的子式相乘。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L62)

### L66 PolyRep.alternant

若 $l(N)=0$，取矩阵 $(x_i^{l(N-1-j)+j})_{i,j}$ 的行列式。否则按定义取零。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=67#L66)

### L72 IsStdTableauSet

要求所选填表的子式积在任意交换系数环上线性无关并张成所有子式积。还要求对任意行枚举，所选填表的权重单项式之和乘零权交替式，等于权重 $l(j)=\sum_{j<h<N}k(h)$ 的交替式。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=76#L72)

### L80 StdTableau

取由 IsStdTableauSet 的选择项所指定的有限集合，类型为该集合的成员子类型，因此继承有限类型结构。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L80)

### L83 类型类实例 L83

把类型 $n$ 送到每个 $\tau$ 均取 $n$ 的常值族。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L83)

### L86 rankAt

rankAt 取第 $\tau$ 个有限行类型 $n_\tau$ 的基数。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L86)

### L90 PolyRep.rowPos

用 equivFin 将第 $\tau$ 个有限行集双射到与其基数相同的标准有限序号集。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L90)

### L94 WeylIndexFam

在每个 $\tau$ 选取行类型为 $n_\tau$、高度上界为 $\mathrm{rankAt}(n,\tau)$、列数为 $\kappa_\tau$ 的标准填表，再对 $\tau$ 取依赖积。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L94)

### L98 WeylIndex

在 WeylIndexFam 中令各处行集均为同一个有限类型 $n$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L98)

### L102 nablaFam

行取依赖和 $(\tau,a)$，用 $\tau$ 作颜色，权重取由各处秩与列数得到的 diagramWeight，代入 nabla。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L102)

### L106 nablaBasis

对第 $\tau$ 个标准填表，先将其行嵌入总行集的 $\tau$ 块，再取 tableauPoly。对所有 $\tau$ 相乘。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L106)

### L110 highestPoly

每处每个高度 $h<N_\tau$ 的所有列均取最前面的 $h$ 行，故 tableauPoly 给相应首要子式的 $\kappa_\tau(h)$ 次幂。最后跨各处相乘。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=111#L110)

### L115 detPow

每处用 equivFin 的逆列举全部行，取该处方阵的子式并取 $e_\tau$ 次幂。把各处所得相乘。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L115)

### L119 PolyRep.genericMatrixAt

第 $\tau$ 个矩阵的 $(a,b)$ 项取多元变量 $X_{(\tau,a,b)}$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L119)

### L123 hookNumber

在整数系数上取由首要子式构成的 highestPoly，并对它与自身应用 Fischer 配对。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L123)

### L127 schurDetExp

若第 $\tau$ 处的新秩严格大于原秩，取 $\kappa_\tau$ 在原秩处的值，否则取零。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L127)

### L130 FitsRanks

逐处要求原秩至多为新秩，并要求严格介于两秩之间的各高度都没有列。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=131#L130)

### L137 rowSubst

把新块第 $b$ 行第 $i$ 列的变量送到 $\sum_a z_\tau(b,a)X_{(\tau,a),i}$。由多项式环的泛性质给出 $R$-代数映射。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=138#L137)

### L142 permArray

入口 $(\tau,a,i)$ 在 $e_\tau(a)=i$ 时取 $1$，其余取 $0$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L142)

### L145 类型类实例 L145

逐处对行先取枚举下标，再取有限序号的自然数值。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L145)

### L149 PolyRep.nablaCombination

以 nablaBasis 为向量族取有限线性组合，系数向量 $\xi$ 映到 $\sum_i\xi_i b_i$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L149)

### L153 PolyRep.evalMat

将变量 $(\tau,a,b)$ 指定为矩阵入口 $z_\tau(a,b)$，用 eval 扩展到整个多项式环。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L153)

### L156 PolyRep.genericMatrixAt_map_evalMat

逐矩阵入口比较，genericMatrixAt 的变量 $X_{(\tau,a,b)}$ 经 evalMat 就是 $z_\tau(a,b)$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=157#L156)

### L159 jet_eq_sum

将 $f$ 展开为其支撑上的单项式和。按 jet 的基延拓公式，指数 $\alpha$ 的项对 $F$ 的贡献是 $f_\alpha(\prod_i\alpha_i!)F_\alpha$，相加即得等式。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=160#L159)

### L162 jet_monomial

由 jet 的单项式定义及第一变量线性性，将 $X^\alpha$ 的配对乘以 $a$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L162)

### L164 jet_mul_X

将 $f$ 展开为单项式。对 $X^\alpha$，左侧取 $F$ 的 $\alpha+e_i$ 项乘 $(\alpha+e_i)!$。右侧偏导的 $\alpha$ 项为 $(\alpha_i+1)F_{\alpha+e_i}$，再乘 $\alpha!$。因 $(\alpha+e_i)!=(\alpha_i+1)\alpha!$，逐项相同。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=165#L164)

### L169 fockPairing_monomial

将多项式 $g$ 视为幂级数，系数不变。用 jet_monomial，再交换乘法因子的次序。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=170#L169)

### L172 fockPairing_C

常数 $C(a)$ 是指数零的单项式。它的阶乘乘积为 $1$，故由单项式配对公式得到 $a$ 乘 $g$ 的常数项。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L172)

### L174 fockPairing_mul_X

在多项式的自然幂级数嵌入上使用 jet_mul_X。由 MvPowerSeries.pderiv_coe，偏导数可移到多项式上。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=175#L174)

### L179 schur

对每一新的标准填表 $i$，先将其子式积按 $z$ 作行替换。再用 invFun 选出其在旧子式积乘 detPow 的线性组合映射下的候选坐标，作为第 $i$ 行。坐标还原依赖后续的在像结论。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=180#L179)

### L184 tableauWeight

逐高度及列编号数出第 $\tau$ 个填表中等于行 $a$ 的条目，把这些计数相加。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L184)

### L190 weylKernel

在 highestPoly 中逐块按 $y$ 的前若干列作行线性替换。依 rowSubst，得到代入 $y^{\mathsf T}x$ 的多项式。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L190)

### L194 weylGram

对通用 Weyl 核，先用所选的 nablaCombination 逆函数取第一组变量的系数，再对所得系数用整数上的逆函数取第二组坐标，组为矩阵。两次取坐标通过对应元素属于线性组合映射的像来实现。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=195#L194)

### L199 toPoly

将整数 Gram 矩阵逐项映入 $R$，用它左乘坐标向量，再以 nablaCombination 转成多项式。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L199)

### L203 weylEval

取第 $i$ 个标准填表的子式积并在阵列 $y$ 处评价。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L203)

### L207 linSubst

将第 $b$ 个变量送到 $\sum_t z_{tb}X_t$，由多项式环的代数泛性质取延拓。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L207)

### L209 fockPairing_linSubst

记线性替换为 $S_z$。对多项式应用乘积法则作归纳，由变量的线性替换式得到 $\partial_i S_z(g)=\sum_b z_{ib}S_z(\partial_b g)$，其中 $i$ 是输出变量指标，$b$ 是输入变量指标。再对配对的第一变量归纳。常数情形用替换保持常数项，加法情形用线性性。若第一变量为 $fX_i$，用 fockPairing_mul_X 先将 $X_i$ 移成对 $S_z(g)$ 的偏导。用上述链式法则并对各项使用归纳假设，得到 $\sum_b z_{ib}\langle S_{z^{\mathsf T}}(f),\partial_b g\rangle$。再用 fockPairing_mul_X 移回各偏导，第一变量正是 $S_{z^{\mathsf T}}(f)\sum_b z_{ib}X_b=S_{z^{\mathsf T}}(fX_i)$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=212#L209)

### L218 weylGramOver

将整数矩阵 weylGram 的每个条目经整数结构映射送到 $R$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L218)

### L220 Monomials

给定有限变量集 $\sigma$ 和自然数 $a$，在所有有限支集的非负整数指数族中取各分量之和为 $a$ 的那些，作为 `Monomials σ a`。这是用指数编码总次数为 $a$ 的单项式。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L220)

### L222 linSubst_eq_bind₁

展开矩阵的 toMvPolynomial。转置使第 $b$ 个替换式的第 $t$ 项系数为 $A_{tb}$，与 linSubst 在生成元上相同，因此两代数映射相等。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=223#L222)

### L227 linSubst_one

由 linSubst_eq_bind₁，单位矩阵的替换在每个变量上都是恒等，故保持 $f$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L227)

### L229 linSubst_mul

用 linSubst_eq_bind₁ 与 bind₁_bind₁。对 $X_b$，复合的 $X_t$ 系数是 $\sum_i A_{ti}B_{ib}$，等于 $(AB)_{tb}$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=230#L229)

### L232 map_linSubst

对替换表达式施系数映射。map_bind₁ 将其穿过替换，变量保持不变，每个线性式的系数经 $\psi$，故得结论。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=233#L232)

### L237 Monomials.degree_eq

Monomials 是总度为 $a$ 的有限支撑幂次向量子类型，成员条件即幂次数之和为 $a$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L237)

### L239 Monomials.isHomogeneous_linSubst

原单项式齐次次数为 $a$。由 linSubst_eq_bind₁，各变量代入一次齐次式，故由 IsHomogeneous.aeval 保留齐次次数。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=241#L239)

### L243 sum_monomials_eq_of_isHomogeneous

逐指数比较系数。若总度为 $a$，和中对应的唯一一项给 $f$ 的该系数。否则和中没有贡献，$f$ 的该系数也由齐次性为零。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=245#L243)

### L249 symPowMatrix

把第 $\alpha$ 列定义为 $X^\alpha$ 经 linSubst 后在次数 $a$ 的单项式基中的系数。单位矩阵由 linSubst_one 给单位算子。对乘积用 linSubst_mul，将中间多项式按 sum_monomials_eq_of_isHomogeneous 展开，线性性使所得系数为矩阵乘积，故定义给幺半群同态。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=252#L249)

### L256 exponentOf

在 $(b,s)$ 处取 $\beta_s(b)$，因指标集有限得到有限支撑函数。若所得函数相等，则固定 $s$ 逐 $b$ 比较，恢复每个 $\beta_s$，故该映射为嵌入。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=257#L256)

### L261 polyOfCoeffs

对每个 $\beta$ 先从 $F$ 取其坐标，再乘以 exponentOf 给出的单项式，将这些线性映射求和。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source#L261)

### L263 symPowMatrix_map

逐矩阵入口使用 map_linSubst，单项式的系数 $1$ 保持。取系数与系数映射可交换，得到矩阵的逐项换系数公式。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=264#L263)

### L271 exists_le_cost_of_vanishing

记 $c(\alpha)=\sum_u\alpha_u/\kappa_u$，取依假设给出的 $g_u$ 并置 $h_u=X_u^{\kappa_u}-g_u$。在点 $z_t$ 的消失理想记为 $\mathfrak m_t$，故 $h_u\in\mathfrak m_t$。取全体 $|\gamma|<d$ 的指数集 $\Gamma$，令 $J(f)$ 收集各 $t$ 的 $f(X+z_t)$ 在 $\Gamma$ 上的系数。平移把 $\mathfrak m_t^d$ 送入原点理想的 $d$ 次幂，故成员在该点的这些系数全为零。两不同点的极大理想互素，从而其 $d$ 次幂互素。给定任意一组系数，在每个点先取规定的次数低于 $d$ 的多项式并平移回该点，再用中国剩余定理拼接。故 $J$ 满射。

令 $b_{\alpha,\gamma}=X^\alpha\prod_u h_u^{\gamma_u}$。若某个 $\alpha_u\ge\kappa_u$，写 $\alpha=\beta+\kappa_u e_u$，则
$$
b_{\alpha,\gamma}=b_{\beta,\gamma+e_u}+g_u b_{\beta,\gamma}.
$$
第一项的 $c(\beta)+|\gamma+e_u|$ 与原来的 $c(\alpha)+|\gamma|$ 相同，第二项逐单项式展开后这个和严格下降，因为 $g_u$ 的每个指数成本小于 $1$。两类项的第一指数成本都严格下降。所有成本在某个固定分母的非负有理数格点上，故按第一指数的成本归纳终止。末端各 $\alpha_u<\kappa_u$。若 $|\gamma|\ge d$，该项属于所有 $\mathfrak m_t^d$，故被 $J$ 消去。于是 $J$ 的目标由 $\alpha_u<\kappa_u,\ |\gamma|<d$ 的 $b_{\alpha,\gamma}$ 的像张成。这样的指标数为 $(\prod_u\kappa_u)|\Gamma|$，至多等于目标维数 $|S||\Gamma|$，所以这些像线性无关。

反设 $f$ 的每个指数成本都小于 $d$。对它的各单项式从 $\gamma=0$ 开始使用同一归约。由于 $c(\alpha)+|\gamma|<d$ 全程保持，末端必有 $|\gamma|<d$，所以 $f$ 本身就在上述族的张成中。题设又给 $J(f)=0$，由像的线性无关性，$f=0$，与假设矛盾。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean&view=source&end=313#L271)
