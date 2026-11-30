# 到较大秩的 theta 提升

### L26 exists_theta_lift_heckePoly

令 $N=\#n$，取目标标准酉空间 $W$ 的秩为 $N+s$。设 $H$ 为 $f$ 的有限部分右稳定子。光滑性使 $H$ 开。取有限处集合 $B$，使标准整水平中在 $B$ 上恒等的元素属于 $H$，并使 $B$ 避开 $f$ 球形处所对应的紧因子及其共轭。再选非零整数 $M$，使模 $M$ 的主同余水平属于 $H$，见 `exists_inf_trivialOn_le` 与 `exists_principalLevel_subset`。取 $z=M^{-1}\mathbf1_{B\cup\bar B}$。由 $2N\le N+s$ 和 `exists_integral_isotropic_frame`，取整矩阵 $x$，使 $x^{\mathrm H}x=0$ 且有一组行构成单位矩阵。有限 Schwartz 向量 $\Psi$ 取真空向量在 Heisenberg 作用下沿 $zx$ 的平移。令 $S_0=\{w:v(z_w)>1\}$，$J$ 取 $H$ 与 $\Psi$ 在 Weil 作用下的稳定子的交。

验证 `IsSharp`。Heisenberg 平移保持内积和有限部分。对与 $S_0$ 不交的处所集合及其共轭，$zx$ 的相应分量整，因此真空投影固定该数据。标准空间的符号都是 $1$，故所需纯净条件成立。质量取 $\langle\Psi,\Psi\rangle/[K_f:J\cap K_f]$。下面核对矩阵系数。对在 $S_0$ 外整的 $g$，若 $g\in J\cap K_f$，它固定 $\Psi$，矩阵系数为 $\langle\Psi,\Psi\rangle$。反之，令 $D=g^{-1}-1$。用 `omega_vacElem` 将 Weil 作用写成带真空投影的表达式，并将左侧向量反平移回真空，再用 `map_projOn_eq_const` 展开投影的平均。平均中以整矩阵 $u$ 为参数的项，只有在 $zxD+ug^{-1}$ 仍整时才可能非零，因为外层真空投影消去非整平移。取 $x$ 的单位矩阵行并减去 $u$ 的对应行，得到必要条件
$$
zD_{ij}+\sum_k u_{\rho(i)k}D_{kj}\in\widehat{\mathcal O}_E\qquad(i,j\in n),
$$
其中 $\rho(i)$ 是 $x$ 中第 $i$ 个单位行。若某处 $w$ 的第 $j$ 列有项估值超过 $1$，选估值最大的 $D_{ij,w}$。求和各项的估值至多该最大值，故 $v(z_wD_{ij,w})\le v(D_{ij,w})$，于是 $v(z_w)\le1$。在这样的 $w$ 处，$g^{-1}$ 已整，故 $D_w$ 整，矛盾。因此 $D$ 整，$g$ 属于标准整水平，并且上式再给出 $zD$ 整。$g^{-1}$ 在 $B$ 上截取的分量因此模 $M$ 同余于 $1$，属于 $H$。将这一分量与 $g$ 相乘后在 $B$ 上恒等，仍在标准整水平，所以也属于 $H$，从而 $g\in H$。又 $x(zD)$ 整，故这个平移固定真空。等式 $x^{\mathrm H}x=0$ 使合成 Heisenberg 平移的相位为 $1$，$b$ 的平凡有限水平角色使整点的行列式因子为 $1$。用 `pairWeil_eq_smul_of_projOn_eq` 计算 $g$ 的作用可知它固定 $\Psi$，即 $g\in J$。所以在 $J\cap K_f$ 外，平均中每一项都为零。这验证所需矩阵系数公式。

由 `isHCParam_hcParameter` 取源、目标的 Harish–Chandra 参数。$\kappa'$ 在高度小于 $N$ 处等于 $\kappa$，而 $c+\kappa'(N)=e$，因为 $c\le e$。因此 `IsHCParam.paramsCorrespond_iff` 给出两参数的对应。由 `isEdge_jointHarmonic` 取无穷处的联合调和向量，与 $\Psi$ 合成提升所用的箭头。由 `toAlgForm` 的满射性把 $f$ 写成某个 adelic 形式 $y$ 的代数形式。设 $F$ 是提升 $y$ 后取其代数形式所得的结果，故它有权 $(\kappa',0)$。$J\subseteq H$ 保证 $y$ 具有水平 $J$。由于 $s>N$，有 $2N<N+s$，故 `rallis_inner_product_euler` 给出提升在此水平上的单射性。$f\ne0$ 因而推出 $F\ne0$。

若 $f$ 在 $w$ 球形，则相应最大紧子群包含于 $H$，故 $w\notin S_0$。在 $w$ 处真空投影固定合成数据，由 `formRep_formLift` 与 `pairWeil_eq_smul_of_projOn_eq`，目标最大紧子群固定提升，所以 $F$ 也球形。若 $w$ 还分裂，且 $f$ 有 Hecke 多项式 $P$，记其倒数归一化的本征多项式为 $R(X)=X^NP(X^{-1})$，以多项式延拓到 $X=0$。应用未分歧球形传递 `isSphericalWith_formLift`，提升的倒数归一化本征多项式为
$$
R(\lambda X)\prod_{l=0}^{s-1}(1-q_w^l\nu X),\qquad
\nu=1.\mathrm{frobValue}(n,w),\qquad
\lambda=\frac{q_w^s\nu}{b.\mathrm{frobValue}(\mathrm{Fin}(N+s),w)}.
$$
这里两个角色在 $w$ 都未分歧，真空条件已证。由 `exists_heckeSplit_eq_smul` 得 $F$ 的各 Hecke 算子本征值，因而构造 $Q$。$F\ne0$ 使 $Q$ 为 $N+s$ 次首一多项式，也允许比较同一向量上的两个本征标量，所以其倒数多项式等于上式。

记 $A$ 为 $b$ 的 `toAlgebraic s s` 在 $w$ 的一致化元处的值，$\theta_l$ 为 `toAlgebraic (N+s) (s-l)` 的对应值。写 $r=\sqrt{q_w}$，$u$ 为分裂特征 $\upsilon$ 在该一致化元处的值，$b_0=b(\varpi_w/\bar\varpi_w)$。由 `frobValue` 与 `toAlgebraic`，
$$
\nu=u^{-N}r^N,\qquad
\lambda=b_0^{-1}u^s r^s,\qquad
A=b_0u^{-s}r^{-s},\qquad
\theta_l=b_0u^{-(N+s)}r^{N-s+2l}.
$$
于是 $\lambda A=1$，$\theta_l=q_w^l\nu A$。对 $X\ne0$，用 `eval_heckePoly` 和 `scaleRoots_eval_mul` 把 $\operatorname{scaleRoots}(Q,A)(X)$ 写成 $X^{N+s}$ 乘提升的倒数多项式在 $A/X$ 处的值。代入上式，$X^N R(1/X)=P(X)$，余下的 $X^s$ 与 $s$ 个线性因子合并成 $\prod_l(X-\theta_l)$。两多项式在无穷多个 $X$ 上相同，故所得多项式恒等式成立。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FEvenRank%2FThetaLift.lean&view=source&end=91#L26)
