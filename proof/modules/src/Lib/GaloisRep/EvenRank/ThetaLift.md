# 到较大秩的 theta 提升

### L26 exists_theta_lift_heckePoly

设源形式 $f\ne0$，权为 $(\kappa,e)$，置 $N=\#n$。目标标准酉空间 $W$ 的秩为 $N+s$，其中 $s>N$。取未分歧角色 $b$，权 $c\le e$。设 $H$ 为 $f$ 的有限部分右稳定子，因光滑性而开。取有限位点集 $B$，使标准整水平中在 $B$ 上恒等的元素属于 $H$，且 $B$ 避开 $f$ 的球形处及其共轭。选非零整数 $M$，使模 $M$ 的主同余水平属于 $H$。取 $z=M^{-1}\mathbf1_{B\cup\bar B}$。由 $2N\le N+s$，可取有限阿代尔整矩阵 $x$，满足 $x^{\mathrm H}x=0$ 且有一组行构成单位矩阵。有限 Schwartz 向量 $\Psi$ 为真空向量沿 $zx$ 的 Heisenberg 平移。设 $S_0=\{w:v(z_w)>1\}$，令 $J$ 为 $H$ 与 $\Psi$ 在 Weil 作用下稳定子的交。 [稳定子的有限位点条件](/proof/notes?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean#l19-exists_inf_trivialon_le) · [在开子群中取主同余水平](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l89-exists_principallevel_subset) · [有限阿代尔整数上的各向同性标架](/proof/notes?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean#l236-exists_integral_isotropic_frame)

验证锐数据条件。Heisenberg 平移保持内积和有限部分。对与 $S_0$ 不交的处所集合及其共轭，$zx$ 的分量整，故真空投影固定该数据。标准空间的符号都是 $1$，满足所需纯净条件。质量为 $\langle\Psi,\Psi\rangle/[K_f:J\cap K_f]$。若在 $S_0$ 外整的 $g$ 属于 $J\cap K_f$，它固定 $\Psi$，矩阵系数为 $\langle\Psi,\Psi\rangle$。否则置 $D=g^{-1}-1$。将 Weil 作用写成带真空投影的表达式，把左侧向量反平移回真空，再展开投影平均。整矩阵 $u$ 对应的项只有在 $zxD+ug^{-1}$ 整时才可能非零，因为外层真空投影消去非整平移。取 $x$ 的单位行并减去 $u$ 的对应行，得到必要条件
$$
zD_{ij}+\sum_k u_{\rho(i)k}D_{kj}\in\widehat{\mathcal O}_E\qquad(i,j\in n),
$$
其中 $\rho(i)$ 是 $x$ 中对应于第 $i$ 个单位行的行号。若某处 $w$ 的第 $j$ 列有项赋值超过 $1$，选赋值最大的 $D_{ij,w}$。求和各项的赋值至多为该最大值，由上式得 $v(z_wD_{ij,w})\le v(D_{ij,w})$，故 $v(z_w)\le1$。这说明该处在 $S_0$ 外，于是 $g^{-1}$ 在该处已整，$D_w$ 也整，矛盾。故 $D$ 整，$g^{-1}$ 整且酉，因而 $g$ 属于标准整水平。再用上式得 $zD$ 整。$g^{-1}$ 在 $B$ 上截取的分量模 $M$ 同余于 $1$，属于 $H$。将这一分量与 $g$ 相乘，结果仍整且在 $B$ 上恒等，故也属于 $H$，得到 $g\in H$。又 $x(zD)$ 整，其平移固定真空。$x^{\mathrm H}x=0$ 使合成 Heisenberg 平移的相位为 $1$，$b$ 的未分歧性使整点的行列式因子为 $1$。因此 $g$ 固定 $\Psi$，即 $g\in J$。所以在 $J\cap K_f$ 外，平均中所有项都为零，矩阵系数公式成立。

取源和目标的 Harish–Chandra 参数。$\kappa'$ 在高度小于 $N$ 处等于 $\kappa$，由 $c\le e$ 得 $c+\kappa'(N)=e$，所以参数符合对应条件。取无穷处联合调和向量，与 $\Psi$ 合成提升的箭头。由阿代尔形式到代数形式的映射满射，选取代表 $f$ 的阿代尔形式 $y$。令 $F$ 为提升后的代数形式，其权为 $(\kappa',0)$。由 $J\subseteq H$，$y$ 有水平 $J$。又 $s>N$ 给 $2N<N+s$，Rallis 内积公式使提升在该水平上单射，故 $f\ne0$ 推出 $F\ne0$。 [收敛范围的 Rallis 内积公式](/proof/notes?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean#l250-rallis_inner_product_euler)

若 $f$ 在 $w$ 球形，相应最大紧子群包含于 $H$，而 $B$ 避开该处及其共轭，故 $w\notin S_0$。此处真空投影固定合成数据。由提升的等变性和真空的紧群作用，目标最大紧子群固定提升，所以 $F$ 也球形。若 $w$ 还分裂，且 $f$ 的 Hecke 多项式为 $P$，令倒数多项式 $R(X)=X^NP(X^{-1})$，按多项式延拓到 $X=0$。未分歧球形传递给出提升的倒数多项式 [未分歧球形 theta 传递](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean#l115-issphericalwith_formlift)
$$
R(\lambda X)\prod_{l=0}^{s-1}(1-q_w^l\nu X),\qquad
\nu=1.\mathrm{frobValue}(n,w),\qquad
\lambda=\frac{q_w^s\nu}{b.\mathrm{frobValue}(\mathrm{Fin}(N+s),w)}.
$$
两个角色在 $w$ 都未分歧，所需真空条件已经验证。由球形传递取得 $F$ 的各个 Hecke 本征值并构造 $Q$。$F\ne0$ 保证 $Q$ 为 $N+s$ 次首一多项式，也允许比较作用于同一向量的两个本征标量。所以 $Q$ 的倒数多项式等于上式。

把 $b$ 变成参数为 $s,s$ 的代数 Hecke 特征，记其在 $w$ 的均匀化元处的值为 $A$。将参数改为 $N+s,s-l$，相应值记为 $\theta_l$。写 $r=\sqrt{q_w}$，$u$ 为分裂特征 $\upsilon$ 在该均匀化元处的值，$b_0=b(\varpi_w/\bar\varpi_w)$。展开 Frobenius 值和代数特征的定义得到
$$
\nu=u^{-N}r^N,\qquad
\lambda=b_0^{-1}u^s r^s,\qquad
A=b_0u^{-s}r^{-s},\qquad
\theta_l=b_0u^{-(N+s)}r^{N-s+2l}.
$$
故 $\lambda A=1$，且 $\theta_l=q_w^l\nu A$。对 $X\ne0$，将 $\operatorname{scaleRoots}(Q,A)(X)$ 写成 $X^{N+s}$ 乘提升的倒数多项式在 $A/X$ 处的值。代入即得 $X^N R(1/X)=P(X)$，余下的 $X^s$ 和 $s$ 个线性因子合成 $\prod_l(X-\theta_l)$。两个多项式在无穷多个 $X$ 处同值，故得到所需恒等式。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FEvenRank%2FThetaLift.lean&view=source&end=91#L26)
