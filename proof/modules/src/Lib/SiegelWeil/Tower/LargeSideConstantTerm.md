# 大侧 theta 提升的常数项和 Hecke L 值

设 $A:W'\leadsto W$ 与 $X:V'\leadsto V$ 均分去一条各向同性直线所生成的双曲平面，并且两分裂都适配。先用轨道展开把常数项化成一个 idèle 积分，再用局部 Gauss 和及 Tate 积分分离有限位置，余下的无穷积分成为小空间上的实数据。 [数学证明 · 沿各向同性直线的轨道展开](/proof/notes?file=src%2FLib%2FSiegelWeil%2FTower%2FConstantTerm.lean#l77-exists_unfold_constant_term)

### L24 lValueProd

记 $Q_S=\prod_{w\in S}\mathrm Nw$，$L^S$ 为去掉 $S\cup\bar S$ 中 Euler 因子的部分 Hecke $L$ 函数。对非负整数 $e$，置

$$
P(e)=Q_S^{e^2}\prod_{j=1}^{e}|L^S(j,\nu)|^2 .
$$

$e=0$ 时为空乘积，故 $P(0)=1$。 [Lean 源码 · 定义常数项比例中的 L 值乘积](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLargeSideConstantTerm.lean&view=source&end=25#L23)

### L29 lValueProdInt

对任意整数 $e$，令 $\Pi(e)=P(\max(e,0))/P(\max(-e,0))$。因此 $e\ge0$ 时是 $P(e)$，$e<0$ 时是 $P(-e)$ 的倒数。这里 $S,\nu$ 来自给定的分裂温和特征标。 [Lean 源码 · 将乘积扩展到整数指标](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLargeSideConstantTerm.lean&view=source&end=29#L27)

### L31 lValueProdInt_pos

有限位的剩余域大小均为正。分裂温和特征标满足无穷权的正性条件，所以其部分 Hecke $L$ 函数在每个正整数 $j$ 非零。各平方模因子都为正，分子、分母的有限乘积也为正，故 $\Pi(e)>0$。 [正权特征标的 L 值非零性](/proof/notes?file=src%2FLib%2FClassField%2FHeckeL%2FAutCharLFunction.lean#l68-autcharhasweightl_ne_zero) · [Lean 源码 · 用正权的 L 值非消失逐项证明正性](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLargeSideConstantTerm.lean&view=source&end=33#L31)

### L39 rankTwist_eq_mul_of_splitting

设分裂去掉的各向同性框架宽度为 $b$。由 $\dim W'=\dim W+2b$，有 $\lfloor\dim W'/2\rfloor=\lfloor\dim W/2\rfloor+b$。把这个等式代入 $\operatorname{rankTwist}(\nu,W')=\nu\upsilon_{U(1)}^{\lfloor\dim W'/2\rfloor}$，便多出因子 $\upsilon_{U(1)}^b$。 [Lean 源码 · 将分裂的秩等式代入角色幂次](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLargeSideConstantTerm.lean&view=source&end=40#L39)

### L45 pairWeil_stdRowDatum_eq_self

设 $k$ 是目标端的整有限酉元，数据的有限部分为标准行函数 $\Phi_s$，其中固定行矩阵 $s$ 整。局部整群作用把 $\Phi_s$ 换成 $Y\mapsto\Phi_s(k^{-1}Y)$。堆叠的方阵左乘块对角元 $1\oplus k^{-1}$，它和逆均整，故支持的整可逆性保持。$\Phi_s$ 在支持上为行列式的逆特征标，替换便增加 $\chi(\det k)$。配对 Weil 角色为 $\nu(\det k)^{-1}\upsilon_{U(1)}(\det k)^{\lfloor\dim W/2\rfloor}$。在整群上，$\nu(\det k)$ 由 $\chi(\det k)$ 给出，$\upsilon_{U(1)}(\det k)=1$。两因子相消，$\Phi_s$ 的完整数据固定。 [数学证明 · 整有限群作用于局部数据](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FThetaIntegralLaws.lean#l66-readsatpairweil_localdatum_of_mem_kf) · [比较整群行列式上的两个角色](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLocalCharacters.lean#l36-splittamecharnu_det_of_mem_kf) · [Lean 源码 · 消去扭转与行数据变换的标量](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLargeSideConstantTerm.lean&view=source&end=52#L42)

### L56 极大紧子群的局部紧性

用于群积分的极大紧子群是紧的拓扑空间，故可用其已有的局部紧性实例和 Haar 测度。 [Lean 源码 · 将极大紧子群的局部紧性实例置于本节](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLargeSideConstantTerm.lean&view=source&end=56#L56)

### L63 exists_constant_term_thetaLarge

设 $n=\dim W$ 为偶数，$r=\dim V$，定义整数 $e=r-n/2$。源 Levi 元由 $(u,g)$ 给定，其中 $u=1$ 或 $r=n$。大空间用实快速衰减数据 $v'$ 和由整矩阵 $sI'_A$ 定义的标准有限行数据。目标是把沿 $A$ 的常数项写成

$$
\gamma_{\mathrm{ct}}\,
\operatorname{ThetaLarge}_{W,V}\!\left(
 \int_{K\times \mathbb A_{E,\infty}^{\times}}
    \operatorname{coneIntegrand}_{\beta,z_*}(v'),\
 \operatorname{stdRowDatum}(s)
\right)(g)
$$

并证明 $\gamma_{\mathrm{ct}}\ne0$ 及 $|\gamma_{\mathrm{ct}}|^2\Pi(e)=C\Pi(e+1)$。这里 $\beta$ 和 $z_*\ge1$ 由秩决定，$C$ 独立于选取的分裂温和特征标。 [Lean 源码 · 大小两侧数据、源点和比例因子的精确条件](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLargeSideConstantTerm.lean&view=source&end=74#L58)

**去掉零向量项。** 标准行函数有右可逆支撑，快速衰减的实数据给核的目标端一致有界性，由此可交换目标 theta 积分和源常数项平均。将源 Levi 与目标点的 Weil 作用移过参数为零的源混合项，参数仍是零。有限切片在零处要求变量行矩阵 $Y$ 满足 $Y K_A=0$。固定行同样满足 $(s I'_A)K_A=0$，因为适配标架的余空间坐标消去各向同性框架。堆叠后的方阵于是消去有左逆的非零列框架 $K_A$。这样的矩阵不可能在标准行函数的整可逆支撑中。零项消失，故使用轨道展开只需对 $\xi\in E^\times$ 求和。 [数学证明 · 先交换积分，再把常数项展开成有理列](/proof/notes?file=src%2FLib%2FSiegelWeil%2FTower%2FConstantTerm.lean#l64-integral_thetaintegral_lineradical) · [参数为零时有限切片的公式](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FEquivariantCoefficients.lean#l127-readsatsourceterm_localdatum) · [Lean 源码 · 检查零项上的标准行函数消失](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLargeSideConstantTerm.lean&view=source&end=106#L98)

**两个混合模型给出同一个 Mellin 族。** 用 $\alpha$ 表示目标 Levi 的 idèle 坐标，令 $\Theta_0$ 为轨道展开中带权 $|\alpha|_{\mathbb A}^{r+1}$ 的被积函数。引入

$$
\Theta_\sigma=\Theta_0\,|\alpha u|_{\mathbb A}^{\sigma},
\qquad
\tau_{\rm true}(z)=z-1-e,\qquad \tau_{\rm false}(z)=-z-e.
$$

有限极大紧子群因 L45 固定标准数据，无穷紧因子则进入实 Weil 向量。用两线混合模型的 Poisson 等式，可在同一 $\Theta_\sigma$ 中换用任一 $\beta$。两侧零项的 Levi 公式将参数变为 $\xi(\alpha u)$，或在 $\beta=\mathrm{false}$ 时变为 $\xi\overline{\alpha u}^{-1}$。秩扭转公式与 $n$ 偶使残余角色化为 $\nu^{\rm bc}(\alpha u)$。幺幂测度因子乘 Levi 零项因子后，$|\alpha u|$ 的幂次是 $e+1+\sigma$ 在真分支，$e+\sigma$ 在假分支。代入 $\sigma=\tau_\beta(z)$，再令 $j_\beta(x)=x$ 或 $\bar x^{-1}$，两边都成为 $|j_\beta(\alpha u)|_{\mathbb A}^{z}$。基变换角色在 $j_\beta$ 下取值相同。 [数学证明 · 两次零项的 Levi 标量](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean#l174-lineterm_pairweil_levi) · [数学证明 · 两个模型的 Poisson 等式](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean#l194-tsum_lineterm) · [Lean 源码 · 将有限紧因子和 Levi 作用移到数据](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLargeSideConstantTerm.lean&view=source&end=119#L108)

**分离有限 Tate 积分和无穷切片。** 局部线项公式给常数 $\ell_\beta\in\mathbb C^\times$ 及 Gauss 因子 $\gamma_0$，其中 $|\gamma_0|^2=Q_S^{-1}$。归一化线参数后，有限部分含函数

$$
F_p(a)=
\begin{cases}
\chi(a_S)^{-1}\chi((\bar a)_S p),
 &a_w\in\mathcal O_w\ (w\notin S\cup\bar S),\qquad a_S,(\bar a)_S p\in\prod_{w\in S}\mathcal O_w^\times,\\
0,&\text{其余情形}.
\end{cases}
$$

原参数 $p$ 是 $S$ 上的均匀化元组。取有限 idèle $c$ 支撑在 $\bar S$，使共轭后在 $S$ 恰得此均匀化元组。这样 $F_p(a)=F_1(ac)$，而 $|c^{-1}|_f=Q_S$。若 $b=\operatorname{scaleIdele}$，置 $B=\operatorname{finIncl}(c^{-1})b$。换元将 $\xi$ 与 $\alpha$ 合为变量 $\xi\,j_\beta(\alpha u) B^{-1}$。主 idèle 的范数和角色均为 $1$，所以对 $E^\times$ 的求和把商积分展开为全 idèle 积分。选择有限乘法 Haar 测度 $\rho_\beta$，使 $j_\beta$ 与无穷、有限分解后的测度为乘积。 [数学证明 · 各向同性线项的 Gauss 因子与实切片](/proof/notes?file=src%2FLib%2FSiegelWeil%2FTower%2FLineGaussSum.lean#l20-exists_lineterm_localdatum) · [用共轭均匀化元组成有限 idèle](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FEquivariantCoefficients.lean#l160-exists_idele_star_eq_unif) · [Lean 源码 · 展开主 idèle 求和并施行换元](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLargeSideConstantTerm.lean&view=source&end=151#L130)

换元后有限积分为 $F_1(a_f)\nu^{\rm bc}_f(a_f)|a_f|_f^z$ 的积分。其支撑在整 idèle 且在 $S\cup\bar S$ 为单位，且在全体整单位上，$F_1\nu^{\rm bc}_f=1$。Tate 有限积分引理在 $z>1$ 时给出 $\eta_\beta L^S(z,\nu)$，其中 $\eta_\beta$ 是整有限单位群的 $\rho_\beta$ 体积，严格为正。无穷积分则由角色的无穷权与 $|a_\infty|^z$ 乘实切片组成，正是 $\operatorname{coneIntegrand}_{\beta,z}$。实切片的加权矩有可积控制，标准行函数的右可逆支撑使小空间核对目标变量一致有界。因此小空间的目标积分和锥积分可交换。设 $\mathcal T_{\beta,z}$ 为由这份锥积分数据得到的小空间 theta 积分。组合后，在 $z>1$ 有

$$
\int\Theta_{\tau_\beta(z)}
=\ell_\beta\gamma_0\,\nu^{\rm bc}(B)|B|_{\mathbb A}^{z}\,
 \eta_\beta L^S(z,\nu)\,\mathcal T_{\beta,z}.
$$

[引用引理 · Tate 有限积分的 Euler 乘积](/proof/notes?file=src%2FLib%2FClassField%2FHeckeL%2FHeckeContinuation.lean#l59-isheckeoftypetate_integral) · [数学证明 · 实锥积分及各阶矩的可积控制](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FEquivariantCoefficients.lean#l37-integrable_coneintegrand) · [Lean 源码 · 验证目标积分和锥积分的联合可积性](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLargeSideConstantTerm.lean&view=source&end=136#L120)

**回到原常数项并计算比例。** 若 $e\ge0$，取 $\beta=\mathrm{true}$、$z_*=e+1$；若 $e<0$，取 $\beta=\mathrm{false}$、$z_*=-e$。两种情形均满足 $\tau_\beta(z_*)=0$。取更大的 $z_1>z_*$，真、假两种极化分别给出正、负的可积 Mellin 参数，夹住 $0$。Mellin 夹逼引理因此给出 $\Theta_0$ 的可积性和积分关于参数的连续性。右边的 $L$ 值与锥积分在 $z\ge1$ 的相关区间也连续，所以分解公式在 $z_*=1$ 的边界仍成立。现在可将 $\Theta_0$ 代回轨道展开，并把有界的 Weil 泛函移过实锥积分。 [数学证明 · Mellin 积分在闭区间可积并连续](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean#l111-mellin_analytic_on_strip) · [Lean 源码 · 由两个极化控制 Mellin 参数两端，并取边界值](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLargeSideConstantTerm.lean&view=source&end=162#L152)

由此 $\gamma_{\mathrm{ct}}=c_1\ell_\beta\gamma_0\,\nu^{\rm bc}(B)|B|_{\mathbb A}^{z_*}\eta_\beta L^S(z_*,\nu)$，其中 $c_1\ne0$ 是轨道积分的测度常数。各因子非零，且角色为单位模。用 $|B|_{\mathbb A}=Q_S|b|_{\mathbb A}$ 及 $|\gamma_0|^2=Q_S^{-1}$，得到

$$
|\gamma_{\mathrm{ct}}|^2
=|c_1\ell_\beta\eta_\beta|^2|b|_{\mathbb A}^{2z_*}\,
 Q_S^{2z_*-1}|L^S(z_*,\nu)|^2.
$$

最后一因子乘积等于 $\Pi(e+1)/\Pi(e)$。当 $e\ge0$ 时，取相邻两项 $P(e+1)/P(e)$，其幂次差是 $2e+1$。当 $e=-z_*<0$ 时，两项取逆，商为 $P(z_*)/P(z_*-1)$，幂次差为 $2z_*-1$。余下的平方模因子独立于温和特征标，正是所求常数 $C$。 [Lean 源码 · 用 Gauss 和归一化和相邻 L 值乘积化简比例](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLargeSideConstantTerm.lean&view=source&end=165#L160)

[Lean 源码](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLargeSideConstantTerm.lean&view=source&end=165#L63)
