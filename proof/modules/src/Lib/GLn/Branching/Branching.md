# Weyl 模的对偶与重数一分支

记 $S_\kappa$ 为 Schur 矩阵，$G_\kappa$ 为 Gram 矩阵，$e_\kappa(y)$ 为标准子式基在阵列 $y$ 处的评价向量。对整向量取多项式 $\mathrm{toPoly}_\kappa(v)$ 时，标准基坐标为 $G_\kappa v$。本节从评价向量的循环性出发，构造整系数的对偶与分支矩阵。[Gram 矩阵](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean#l91-topoly_weyleval) · [分支多项式的整数分母界](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean#l168-polyrepexists_smul_weylkernel_mul_eq_topoly)

### L30 PolyRep.ext_schur_weylEval

设 $K$ 为特征零域，$P_e$ 为任意行编号所给的置换阵列。对前 $n_\tau$ 列均组成可逆方阵的阵列 $y$，有 $e_\kappa(y)=S_\kappa(g)e_\kappa(P_e)$，其中 $g$ 是把 $y$ 的前 $n_\tau$ 列按 $e$ 重编号所得的方阵族。因此所给两线性映射在全部这些评价向量上相等。评价外延性允许排除行列式为零的集合，故两映射相等。[评价外延性](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean#l32-polyrepext_weyleval) · [Lean 源码 · 证明](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=34#L27)

### L40 scalar_of_commute_schur

设 $T$ 与所有酉方阵族的 $S_\kappa(g)$ 可交换，令 $v=e_\kappa(P_e)$，这里 $e$ 为固定行编号。每个坐标的 $(TS_\kappa(g)-S_\kappa(g)T)v$ 是矩阵条目的复多项式。酉矩阵族的 Zariski 稠密性使该式对所有方阵族成立。[稠密性的证明](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean#l41-polyrepzariski_dense_unitary) · [Lean 源码 · 延拓](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=45#L36)

把任一行乘 $2$ 时，$v$ 的特征值是 $2^{\lambda_\tau(e_\tau(a))}$，这来自置换阵核的行次数和 $\mathrm{toPoly}$ 的单射性。交换性说明 $Tv$ 有相同对角权，故其非零坐标只能来自在每一行具有该次数的表格。对线性形式 $b\mapsto\langle\mathrm{toPoly}_\kappa(Tv),b\rangle_{\mathrm F}$ 用标准基评价引理，结合 Fischer 配对读出坐标的公式，推出 $Tv$ 是 $v$ 的标量倍。于是 $T$ 在 $S_\kappa(g)v$ 的整个可逆矩阵轨道上等于同一标量，由 L30 得 $T$ 为标量矩阵。[标准基评价引理](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean#l65-map_nablabasis_eq_mul_weyleval) · [Lean 源码 · 标量性](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=53#L46)

[Lean 源码](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=53#L40)

### L70 PolyRep.exists_int_duality_matrix

设 $e'$ 为 $e$ 的逆序，且每块秩 $m$ 的两种形状满足 $\kappa'(h)=\kappa(m-h)$ 对 $1\le h<m$。给定 $\kappa'$ 的一个高度 $h$ 子式，设其行列表为 $I$。把行列表 $\rho$ 排成 $e$ 的前 $h$ 行接上其余行的逆序，取行置换 $\pi$ 把 $\rho$ 的前 $h$ 项依序送到 $I$。对可逆 $g$，令 $U=(g^{\mathsf T})_{\rho,\pi\rho}$。则 $U^{-1}$ 的左上块就是 $g^{-\mathsf T}P_e$ 的待求子式，$U$ 的右下块转置后是 $gP_{e'}$ 上对应的补子式。

若 $A,B$ 是 $U^{-1}$ 的上方两块，则左乘 $\begin{pmatrix}A&B\\0&I\end{pmatrix}$ 把 $U$ 的上方两块变为 $I,0$。取行列式得到 $\det(A)\det(U)=\det(U_{\mathrm{tail,tail}})$。因为 $\det(U)=\operatorname{sgn}(\pi)\det(g)$，可把 $\det(g)$ 乘原子式写成带符号的补子式。此运算在任意交换环上成立，只要求 $\det(g)$ 是单位。[Lean 源码 · 补子式等式](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=91#L73)

每个目标基元逐列取补子式后是形状 $\kappa$ 的整数半不变多项式，按整数标准基展开，把坐标收作一行。所得整数矩阵 $J$ 作用于 $S_\kappa(g)e_\kappa(P_{e'})$，逐位点多出一个行列式幂，其指数是该位点 $\kappa'$ 的列总数。因而结果等于该因子乘 $S_{\kappa'}(g^{-\mathsf T})e_{\kappa'}(P_e)$。[Lean 源码 · 整数展开](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=95#L80)

[Lean 源码](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=95#L70)

### L102 exists_dual_isometry

用 L70 正反各构造一次，令 $J$ 从 $\kappa'$ 到 $\kappa$，$J'$ 作反向映射。反射高度保持每块总列数，记共同的行列式因子为 $\delta(g)=\prod_\tau\det(g_\tau)^{\sum_{0<h<n_\tau}\kappa_\tau(h)}$。在 L30 的循环向量轨道上，两个方向复合给出 $\delta(g)\delta(g^{-\mathsf T})=1$，故 $JJ'=I$、$J'J=I$。把 L70 应用于两个群元素的乘积，在同一轨道上比较，也得到 $S_\kappa(g^{-\mathsf T})J=\delta(g)^{-1}JS_{\kappa'}(g)$。取 $g=I$ 给出 $J e_{\kappa'}(P_e)=e_\kappa(P_{e'})$。[Lean 源码 · 互逆与等变性](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=112#L97)

在复数上，酉矩阵的 Schur 作用保持 Gram 内积，且 $\delta(g)$ 的模为 $1$。故 $J^{\mathsf T}G_\kappa J$ 定义的内积也由 $\kappa'$ 的酉作用保持，所以 $G_{\kappa'}^{-1}J^{\mathsf T}G_\kappa J$ 与所有该酉作用可交换。由 L40，它是标量。两个置换阵评价向量的范数平方均为 $1$，在 $e_{\kappa'}(P_e)$ 上比较得到标量为 $1$。复数等式两侧均为整数矩阵，故 $J^{\mathsf T}G_\kappa J=G_{\kappa'}$ 在整数上成立。[Lean 源码 · 等距性](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=120#L113)

[Lean 源码](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=120#L102)

### L139 SpansBranchingMaps

对整数形状 $\kappa,\kappa_0$ 及行列式扭转 $e,e_0$，这一性质要求每个复矩阵 $T$，若对每个酉矩阵族 $g$ 有 $T\rho_{\kappa,e}(\operatorname{diag}(g,1))=\rho_{\kappa_0,e_0}(g)T$，就必须是给定矩阵 $A$ 的标量倍。[Lean 源码 · 定义](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=141#L134)

### L148 PolyRep.exists_cyclic_lower_triangular

用编号 $E$ 把新增行放在最后，设 $v_0=e_\kappa(P_E)$。逐块令 $u$ 为单位阵加上末行其余位置的 $1$。对任意矩阵 $M$ 定义上三角矩阵 $Q(M)$，严格上三角部分取 $M$ 的相应条目，第 $c$ 个对角项取 $M_{*,c}-\sum_{d<c}M_{dc}$，其中 $*$ 表示新增行。于是 $uQ(M)$ 的末行等于 $M$ 的末行，其余各行等于 $Q(M)$ 的相应行。所以 $u+M-uQ(M)=\operatorname{diag}(g,1)u$，其中 $g$ 为原行上的下三角块。[Lean 源码 · 矩阵分解](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=162#L148)

取 $v=S_\kappa(u)v_0$。若行向量 $r$ 杀掉每个 $S_\kappa(\operatorname{diag}(g,1))v$，则多项式 $P(Y)=rS_\kappa(Y)v_0$ 在下式给出的每个 $Y$ 上消失。

$$
Y=(u+M-uQ(M))(I+Q(M))=u+M+(M-uQ(M))Q(M).
$$

这是因为 $I+Q(M)$ 上三角，借助置换核的行权公式，其 Schur 作用在 $v_0$ 上仅乘一个标量。$M\mapsto Y$ 在零点的导数是恒等映射，满射导数引理使 $P$ 恒为零。于是 $r$ 杀掉 $v_0$ 的全部可逆矩阵轨道，由 L30 得 $r=0$。[满射导数消失引理](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSubmersionZero.lean#l30-eq_zero_of_submersion) · [Lean 源码 · 循环性](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=165#L154)

[Lean 源码](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=165#L148)

### L172 PolyRep.exists_int_branching_of_weylKernel

设 $m_\tau$ 为原行数，令 $F$ 为扩展行上的分支多项式，即新增行排第一的 $\gamma$ 核乘新增行排最后的 $\kappa'$ 核。记 $d_\tau=\kappa'_\tau(m_\tau)$、$\ell_\tau=\sum_{0<h\le m_\tau}\gamma_\tau(h)$，并写 $L(u)=D\,\mathrm{toPoly}_{\kappa_0}(u)$，其中 $D(X)=\prod_\tau\det(X_\tau)^{d_\tau}$。对原行阵列 $x$ 取按固定行序排列的方块 $X$，设 $K(x,y)=F(\operatorname{diag}(X^{\mathsf T},1)y)$。它对 $y$ 是形状 $\gamma+\kappa'$ 的半不变多项式，且对原行作用有

$$
L\!\left(\left(\prod_\tau\det(g_\tau)^{d_\tau}\right)S_{\kappa_0}(g)u\right)(x)
=L(u)(g^{\mathsf T}x).
$$

[Lean 源码 · 核与作用](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=187#L168)

**先处理新增行形如 $(a_\tau,0,\ldots,0)$ 的阵列。** 对 $\gamma$ 的每个高度 $h$ 子式沿首行展开，提出 $a_\tau$，剩下原行的前 $h-1$ 行与列 $1,\ldots,h-1$。转置后这是循环移位行编号下形状 $\gamma(\cdot+1)$ 对应的子式。$\kappa'$ 的子式保持原编号，其中高度恰为 $m_\tau$ 的子式另外提出满块行列式因子。记 $Y$ 为 $y$ 的原行方块。将前提中两核的乘积等式代入，得到 $cK(x,y)$ 等于把下式中的向量经 $L$ 后在 $x$ 处评价。

$$
\left(\prod_\tau a_\tau^{\ell_\tau}\det(Y_\tau)^{d_\tau}\right)S_{\kappa_0}(Y)\eta.
$$

这一计算也可在以所有 $y$ 条目为变量的整数多项式环中进行，因为方阵作用和这些子式公式都保系数映射。[Lean 源码 · 沿新增行展开](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=200#L188)

**从符号矩阵提取整数坐标。** 对一般符号阵列 $y$，在每块右乘上三角矩阵，其对角全为 $a_\tau=y_{\tau,*,0}$，首行的第 $j>0$ 项为 $-y_{\tau,*,j}$，其余非对角项为零。这样新增行在第一列之后变为零。半不变性使 $K$ 只乘以各 $a_\tau$ 的幂积，即一个系数为 $1$ 的单项式。前一步说明变换后的 $cK$ 属于 $L$ 的像。取 $y$ 的系数时，$L$ 的整数系数与取系数交换，乘单项式仅平移指数，故原 $cK(x,y)$ 的每个 $y$ 单项式系数属于 $L$ 的整数像。由标准基换坐标保持加法系数条件的引理，按 $y$ 的标准基展开时，每个系数仍属于同一像。各取一个整数原像为列，组成 $B$，于是 $L(Be_{\gamma+\kappa'}(y))(x)=cK(x,y)$。[标准基换坐标引理](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean#l98-polyrepcoord_mem_of_coeff_mem) · [Lean 源码 · 提取整数矩阵](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=213#L201)

**还原等变性。** 把 $y$ 换为 $\operatorname{diag}(g,s)y$，用 $X^{\mathsf T}g=(g^{\mathsf T}X)^{\mathsf T}$ 和新增行的次数可把 $K$ 写成 $\left(\prod_\tau s_\tau^{\ell_\tau}\right)K(g^{\mathsf T}x,y)$。在特征零域上，$L$ 由 $\mathrm{toPoly}$ 单射及 $D$ 正则而单射。因此用评价向量的外延性得到

$$
 B S_{\gamma+\kappa'}(\operatorname{diag}(g,s))
 =\left(\prod_\tau s_\tau^{\ell_\tau}\det(g_\tau)^{d_\tau}\right)S_{\kappa_0}(g)B.
$$

令 $x$ 为原行的固定置换阵列，则 $X=I$、$D(X)=1$。评价等式变成 $cF$ 的标准基坐标行等于 $(G_{\kappa_0}e_{\kappa_0}(x))^{\mathsf T}B$。[Lean 源码 · 等变性与坐标](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=222#L214)

[Lean 源码](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=222#L172)

### L230 exists_branching_matrix

设大秩形状 $\kappa=\gamma+\kappa'$。在每个块，原秩形状满足 $\kappa_0(h)=\kappa'(h)+\gamma(h+1)$ 对 $0<h<m_\tau$，并设 $\kappa'_\tau(h)=0$ 对 $h<q$。在原行上令 $f$ 把固定编号循环向前移一格，则固定编号 $p_\tau(a)\le f_\tau(a)+1$。由分母引理得到整数 $c>0$ 与 $\eta$，满足 L172 的前提，且 $c\le (L^L)^3$ 当高列总盒数至多为 $L$。L172 给出整数矩阵 $B$。若大秩行列式扭转为 $e_\tau$，则块对角的行列式 $\det(g_\tau)s_\tau$ 产生两份因子，分别并入原秩扭转 $e_{0,\tau}=e_\tau+\kappa'_\tau(m_\tau)$ 与新增行次数 $e_\tau+\ell_\tau$。[分母引理](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean#l168-polyrepexists_smul_weylkernel_mul_eq_topoly) · [Lean 源码 · 矩阵构造](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=244#L224)

**算子范数。** 记 $T=B_{\mathbb C}$，记其 Gram 伴随为 $C=G_\kappa^{-1}T^{\mathsf T}G_{\kappa_0}$。对酉 $g$，两边的 Schur 矩阵均保持相应 Gram 内积，且 L172 在 $s=1$ 时的行列式因子模为 $1$，故取伴随后可推出 $TC$ 与 $S_{\kappa_0}(g)$ 交换。由 L40 有 $TC=\lambda I$。以原秩固定置换评价向量 $v_0$ 检验，$\lambda=\|Cv_0\|_\kappa^2$，因为 $\|v_0\|_{\kappa_0}^2=1$。Cauchy–Schwarz 给出

$$
\|T\xi\|_{\kappa_0}^4
\le\|CT\xi\|_\kappa^2\|\xi\|_\kappa^2
=\lambda\|T\xi\|_{\kappa_0}^2\|\xi\|_\kappa^2.
$$

在 $\|T\xi\|_{\kappa_0}^2>0$ 时约去该因子，零值时目标自动成立。L172 的坐标式给出 $\mathrm{toPoly}_\kappa(Cv_0)=cF$。$F$ 的两个因子是置换阵处的核，分别对应 Gram 范数为 $1$ 的评价向量。用范数平方的乘法不等式，得 $\lambda\le c^2\le ((L^L)^3)^2$。[Gram 范数乘积界](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean#l127-weylnormsq_le_mul_of_topoly_eq) · [Lean 源码 · 范数估计](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=261#L245)

**重数一。** 令 $x^{\mathsf T}=v_0^{\mathsf T}G_{\kappa_0}$，取 L148 的下三角循环向量 $v$。设矩阵 $U$ 满足 L172 在 $s=1$ 时的等变关系。若 $x^{\mathsf T}Uv=0$，则对下三角 $g$，$x^{\mathsf T}S_{\kappa_0}(g)$ 是 $x^{\mathsf T}$ 的标量倍。这来自固定置换核的三角行权。把 $S_\kappa(\operatorname{diag}(g,1))$ 经等变性移到 $U$ 左侧，结论是行向量 $x^{\mathsf T}U$ 杀掉 $v$ 的下三角轨道。由 L148 得 $x^{\mathsf T}U=0$。再对可逆 $g$ 应用等变性并除去非零行列式因子，得 $x^{\mathsf T}S_{\kappa_0}(g)U=0$。Gram 转置关系把这些行写成 $S_{\kappa_0}(g^{\mathsf T})v_0$ 的 Gram 对偶。由 L30 和 Gram 非退化，$U=0$。[Lean 源码 · 证明一个矩阵系数决定等变映射](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=270#L262)

所构造的 $B$ 非零，因为其坐标式给出 $cF$，两个核各在自己的置换阵取值 $1$，所以它们在多项式整环中的积非零。前述判据因而给出 $x^{\mathsf T}Bv\ne0$。任一满足 $\mathrm{SpansBranchingMaps}$ 前提的矩阵，先约去两边共同的行列式扭转，再用酉矩阵的 Zariski 稠密性延拓到全部 $g$。从它减去适当的 $B$ 倍数，使 $x^{\mathsf T}Uv=0$，前述判据即给出差矩阵为零。[Lean 源码 · 重数一结论](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=276#L271)

[Lean 源码](/?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean&view=source&end=276#L230)
