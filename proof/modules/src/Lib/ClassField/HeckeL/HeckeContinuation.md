# Hecke L 函数在 s = 1 的解析延拓与非消失

### L23 CharUnramifiedAt.apply_locIdele_eq_zpow

令 $k=-\log v(x)$，以 $\pi_w$ 表示一致化元。因为 $v(\pi_w)=\exp(-1)$，$x\pi_w^{-k}$ 的赋值为 $1$。由无分歧假设，其单处伊代尔的特征值为 $1$。利用特征和 `locIdele` 的乘法性，移项得 $\psi(\operatorname{locIdele}(w,x))=\psi(\operatorname{locIdele}(w,\pi_w))^k$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FHeckeContinuation.lean&view=source&end=26#L23)

### L36 IsHeckeOfType.norm_eq_one

令 $U$ 为 $x\mapsto|\psi(x)|$ 的核。它含 $\psi$ 的开核，所以开。在主伊代尔上，`IsHeckeOfType` 给出的补偿因子都来自模为 $1$ 的无限处相位。对定义等式取模，得所有主伊代尔都在 $U$ 中。由 `finiteIndex_idele_subgroup_of_isOpen`，$U$ 的指数 $d$ 有限且正；对任意 $x$，$x^d\in U$，故 $|\psi(x)|^d=1$。因 $|\psi(x)|>0$，它等于 $1$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FHeckeContinuation.lean&view=source&end=39#L36)

### L41 IsHeckeOfType.norm_heckeCoeff_le

由 `heckeCoeff`，$v\in S$ 时系数为零；$v\notin S$ 时它是 $\psi$ 在一致化元伊代尔上的值。后者由 `IsHeckeOfType.norm_eq_one` 模为 $1$，所以两种情形的模都至多 $1$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FHeckeContinuation.lean&view=source&end=42#L41)

### L44 IsHeckeOfType.pow

$\psi^d$ 的核包含 $\psi$ 的开核，故开。将原来的主伊代尔恒等式取 $d$ 次幂，有限乘积的幂可逐项分配，相位的指数由 $n_w$ 变为 $dn_w$。这正是 $\psi^d$ 的所需无穷型恒等式。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FHeckeContinuation.lean&view=source&end=45#L44)

### L49 IsHeckeOfType.ne_one

设 $\psi=1$。则由主伊代尔恒等式，函数
\[
(y_u)_u\longmapsto\prod_u (y_u/|y_u|)^{n_u}
\]
在 $K^\times$ 的无限处像上恒等于 $1$。在所有坐标非零的区域它连续。由于 $K$ 是 CM 域，由 `denseRange_Φ`，该像在这一开区域稠密，所以函数在那里也恒为 $1$。由 $n\ne0$，取 $w$ 使 $n_w\ne0$，令 $y_w=\exp(i\pi/n_w)$，其余 $y_u=1$。这个元组的函数值为 $-1$，矛盾。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FHeckeContinuation.lean&view=source&end=53#L49)

### L59 IsHeckeOfType.tate_integral

设 $J$ 为处处整单位的有限 idèle 群，$V$ 是含单位元的开集。置 $W=J\cap V$、$\kappa=\mu(W)$。因为 $W$ 开且含 $1$，Haar 测度为正。又 $J$ 紧，故 $\mu(W)$ 有限。因此把 $\kappa$ 视为实数时仍非零。令 $d$ 为有限 idèle 的除子同态。它以 $J$ 为核，将均匀化元 idèle $\varpi_v$ 送到素理想 $v$。有限 idèle 整当且仅当除子的全部重数非负。将素处的 Hecke 系数按素因子分解乘法延拓为理想函数 $\chi$，令 $\chi(0)=0$。由于每个素处系数的模至多 $1$，每个 $\chi(I)$ 的模也至多 $1$。 [有限 idèle 的除子同态](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean#l30-exists_idele_divisor_hom)

固定 $s>1$，记 $Z(x)=f(x)\psi(x)|x|_f^s$。若 $f(x)\ne0$，$x$ 的各分量都整，故 $d(x)$ 对应一个非零整理想。对每个非零整理想 $I$，把 $Z$ 限制到 $d(x)=I$ 的纤维。若 $I$ 含 $S$ 中的素因子，则该纤维上 $f$ 为零，且 $\chi(I)=0$。否则可写 $x=b_I u$，其中 $b_I$ 是按 $I$ 的素因数分解取一致化元伊代尔的乘积，$u\in J$。两者 $x,u$ 都整，并在 $S$ 的分量相同，故 $f(x)=f(u)$。由 $f(u)\psi(u)=\mathbf 1_V(u)$、$\psi(b_I)=\chi(I)$ 以及 $|b_I|_f=N(I)^{-1}$，得到
\[
\mathbf 1_{\{d=I\}}(x)Z(x)
  =\chi(I)N(I)^{-s}\,\mathbf 1_W(b_I^{-1}x).
\]
纤维之外右边也为零，因为 $d(b_I)=I$、$W\subset J$。这条等式在 $I$ 含 $S$ 的素因子时两边均为零；零理想也不可能是伊代尔的除子，其项按零处理。

因此 $Z$ 是这些函数的逐点和。理想集可数，因为每个绝对范数的纤维有限。由 Haar 左不变性，每项的积分是 $\kappa\chi(I)N(I)^{-s}$，其模积分是 $\kappa|\chi(I)|N(I)^{-s}$。后者求和有限（`summable_absNorm_rpow`）。由 `hasSum_integral_of_summable_integral_norm`，$Z$ 可积并可逐项积分。最后 `hasSum_eulerProd` 把该理想级数求和为所需的部分欧拉乘积，从而得到积分等式。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FHeckeContinuation.lean&view=source&end=97#L59)

### L107 IsHeckeOfType.exists_analyticAt_one_eulerProd

**构造全伊代尔特征与有限积分。** 对每个无限处 $w$，取从混合实代数 $K_\infty$ 到 $\mathbb C$ 的连续实代数同态 $p_w$，使其在对角的 $K$ 上与 $\Phi_w$ 相同。具体取实坐标嵌入 $\mathbb C$，或取相应复坐标并按代表的选择施以共轭。于是
\[
X(t,a)=\psi(a)\prod_w(p_w(t)/|p_w(t)|)^{n_w}
\]
是全伊代尔的复值乘法特征，在主伊代尔上为 $1$，且在无限分量上连续。取 $\psi(a)\ne1$ 的 $a$，在无限分量选择正标量 $|a|_f^{-1/[K:\mathbb Q]}$，使所得伊代尔 $c$ 的模量为 $1$。这个正标量的相位全为 $1$，故 $X(c)=\psi(a)\ne1$。

记 $\widehat{\mathcal O}_K$ 为有限整 adele 环。$J\setminus\ker\psi$ 在处处整单位的紧群 $J$ 中紧，其底层 adele 的像闭且避开 $1$。因此 $\widehat{\mathcal O}_K$ 内该像的补集是 $1$ 的邻域，含 $1+M\widehat{\mathcal O}_K$，其中 $M$ 是非零自然数（`mem_nhds_zero_finAdele_iff`）。令 $d=M^{-1}$，$V=\{a:d(a-1)\in\widehat{\mathcal O}_K\}$，$T=\{v:v(d_v)>1\}$。$T$ 有限。$V$ 中的元素整，其中整单位被 $\psi$ 杀掉；又在 $T$ 处，$v(d_v)>1$ 迫使 $v(a_v-1)<1$，所以 $a_v$ 为单位。对整的 $a$，$T$ 外的 $v(d_v)v(a_v-1)\le1$ 自动成立，故是否在 $V$ 中只取决于 $T$ 分量。取有限测试函数 $\mathbf 1_V$，由 `IsHeckeOfType.tate_integral`，它与 $\psi(a)|a|_f^s$ 的积分在 $s>1$ 等于 $\kappa L^T(s,\psi)$，其中 $\kappa=\mu_f(J\cap V)\ne0$。

**展开全局积分。** 令 $N(a)$ 为全伊代尔模量，$A_\rho(s)$ 为无限处的积分，积分函数为 $\max(\rho-\operatorname{dist}(t,1),0)\,X(t,1)N(t,1)^s$。取 $0<r<1$，使得以 $1$ 为中心的闭球属于单位开集，且其中 $X(t,1)$ 的实部为正。这可由单位嵌入为开映射及 $X(1,1)=1$ 得到。对 $0<\rho\le r$，积分函数有紧支撑且连续，故对每个实 $s$ 都可积。在 $s=1,\rho=r/3$ 时，它的实部非负且在 $1$ 处为正，所以 $A_{r/3}(1)\ne0$。又由 `mellin_analytic_on_strip` 用端点 $0,2$，$A_{r/3}$ 在 $1$ 实解析。

记 $\Theta_\rho(a)$ 为 `adelicTent` 沿主伊代尔的和，其中无限处半径为 $\rho$，有限处测试函数为 $\mathbf 1_V$。由 `exists_abs_sub_thetaSum_le`，主伊代尔群离散。全伊代尔上的积分因测试函数和模量按有限与无限部分分解而等于 $A_\rho(s)\kappa L^T(s,\psi)$。用 `integral_quotMeasure_tsum` 展开，这也是伊代尔类上 $X(a)\Theta_\rho(a)N(a)^s$ 的积分：$X$ 和模量在主伊代尔上都为 $1$，可以从和中提出。同样对模量为 $1$ 的 $c$ 平移，$X(c)X(a)\Theta_\rho(ca)N(a)^s$ 可积且积分相同，来自 Haar 左不变性。于是对 $s>1$，函数
\[
D_s(a)=X(c)X(a)\big(\Theta_{r/3}(a)-\Theta_{r/3}(ca)\big)N(a)^s
\]
的积分 $F(s)$ 等于 $(X(c)-1)\kappa A_{r/3}(s)L^T(s,\psi)$。

**越过 $1$ 并还原删去的欧拉因子。** `exists_abs_sub_thetaSum_le` 还给出 $\delta>0$ 和 $C$，使每个模量的 $\Theta_{r/3}$ 共享一个主项，误差至多 $C N(a)^\delta|\Theta_r(a)|$。因 $N(ca)=N(a)$，比较两处可消去主项，得
\[
|\Theta_{r/3}(a)-\Theta_{r/3}(ca)|
 \le C N(a)^\delta\big(|\Theta_r(a)|+|\Theta_r(ca)|\big).
\]
取 $\sigma=1-\delta/2$。由于 $X$ 的模为一，$|D_\sigma(a)|$ 不超过 $C N(a)^{\sigma+\delta}(|\Theta_r(a)|+|\Theta_r(ca)|)$。其中 $\sigma+\delta>1$，故由半径取 $r$ 时的展开，两项都有有限模积分。$D_2$ 也可积，且模量正而可测。由 Mellin 积分的解析性，$F$ 在 $1$ 实解析。此前构造的分母 $G(s)=(X(c)-1)\kappa A_{r/3}(s)$ 在 $1$ 也实解析，且 $G(1)\ne0$。 [Mellin 积分在收敛带内的解析性](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FHolomorphicIntegral.lean#l111-mellin_analytic_on_strip) · [只依赖模量的主项及误差界](/proof/notes?file=src%2FLib%2FClassField%2FHeckeL%2FIdelicThetaSum.lean#l62-exists_abs_sub_thetasum_le)

最后对有限集 $Q$ 记 $P_Q(s)=\prod_{v\in Q}(1-\psi(\varpi_v)q_v^{-s})$。由 `eulerProd_erase`，$P_T,P_S$ 在 $1$ 实解析且非零，并且 $s>1$ 时 $L^Q=L^\varnothing P_Q$。因此 $F(s)P_S(s)/(G(s)P_T(s))$ 在 $1$ 实解析，并在足够接近 $1$ 的右侧等于 $L^S(s,\psi)$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FHeckeContinuation.lean&view=source&end=162#L107)

### L167 IsHeckeOfType.exists_hasPrimeDensity

由 `IsHeckeOfType.exists_analyticAt_one_eulerProd`，取在 $1$ 解析且在其右侧与该欧拉乘积相同的 $F$。由 `eulerProd_eq_exp`，乘积在 $s>1$ 连续且非零；在 $1$ 的右极限等于 $F(1)$，所以 `extendFrom` 给出的值也等于 $F(1)$，得到 $[1,\infty)$ 上的连续性。因为 $F$ 在任意足够小的右邻域有非零值，解析函数的零点阶数分解给出 $m\in\mathbb N$ 及在 $1$ 解析的 $G$，其中 $G(1)\ne0$，且在 $1$ 附近 $F(s)=(s-1)^mG(s)$。若 $m=0$，则 $F(1)=G(1)\ne0$，故整个 $s\ge1$ 的范围非零。对一般 $m$，$(s-1)^{-m}L^S(s,\psi)\to G(1)$。用 `hasPrimeDensity_of_tendsto`，得到系数密度 $-m$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FHeckeContinuation.lean&view=source&end=177#L167)

### L184 IsHeckeOfType.eulerProd_ne_zero

由 $\psi^2\ne1$，$\psi,\psi^2$ 都非平凡。分别用 `IsHeckeOfType.pow` 和 `IsHeckeOfType.exists_hasPrimeDensity`，令其系数密度为 $-m_1,-m_2$，其中两个 $m_i$ 都是自然数。对 $v\notin S$，设 $z=\psi(\varpi_v)$，由 `IsHeckeOfType.norm_eq_one`，$|z|=1$。于是
\[
3+4\operatorname{Re}z+\operatorname{Re}(z^2)
  =2(1+\operatorname{Re}z)^2\ge0.
\]
$S$ 有限，所以可由 `HasPrimeDensity.sum` 和 `HasPrimeDensity.re_le_re`，把常数 $-3$ 的密度同权重为 $4,1$ 的两个系数族的密度比较，得 $-3\le-4m_1-m_2$。因此 $m_1=0$。其对应的非消失分支给出 $L^S(s,\psi)\ne0$ 对所有实 $s\ge1$ 成立。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FHeckeContinuation.lean&view=source&end=190#L184)
