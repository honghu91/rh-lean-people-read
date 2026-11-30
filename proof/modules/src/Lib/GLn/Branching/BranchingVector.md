# Weyl 格的范数与分支向量的分母

记 $b_i^\kappa$ 为形状 $\kappa$ 的标准子式基，$e_\kappa(y)=(b_i^\kappa(y))_i$ 为其在矩阵阵列 $y$ 上的评价向量，$G_\kappa$ 为整数 Gram 矩阵。向量 $\xi$ 所附的多项式 $\mathrm{toPoly}_\kappa(\xi)$ 在标准基中的列坐标是 $G_\kappa\xi$。核 $K_\kappa(z,y)$ 对每个高度取 $y^{\mathsf T}z$ 相应块的左上子式，再按列数取幂并相乘。[核与评价向量](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean#l91-topoly_weyleval)

### L23 weylNormSq

在复坐标空间上定义 $\|\xi\|_\kappa^2=\Re(\xi^*G_\kappa\xi)$，其中 $\xi^*$ 为共轭转置，$G_\kappa$ 由整数系数映到复数。[Lean 源码 · 定义](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=23#L19)

### L25 weylNormSq_nonneg

整数 Gram 矩阵映到复数后正定，故它的二次型取非负实值。取实部便得 $\|\xi\|_\kappa^2\ge 0$。[正定性的证明](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean#l177-weylgram_posdef) · [Lean 源码 · 证明](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=26#L25)

### L28 weylNormSq_smul

对 $t\in\mathbb C$，把 $t\xi$ 代入二次型。左侧提出 $\bar t$，右侧提出 $t$，乘积 $|t|^2$ 可提出实部，得到 $\|t\xi\|_\kappa^2=|t|^2\|\xi\|_\kappa^2$。[Lean 源码 · 证明](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=29#L28)

### L31 weylNormSq_comp_smul

设 $\sigma:\mathbb C\to\mathbb C$ 保乘法。逐坐标有 $\sigma(t\xi_i)=\sigma(t)\sigma(\xi_i)$，故把标量齐次性用于 $\sigma(t)$ 和 $\sigma\circ\xi$，得到 $\|\sigma\circ(t\xi)\|_\kappa^2=|\sigma(t)|^2\|\sigma\circ\xi\|_\kappa^2$。[Lean 源码 · 证明](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=32#L31)

### L36 PolyRep.analyticOnNhd_evalMat

每个矩阵条目是矩阵空间上的复连续线性泛函。把多项式 $P$ 评价于这些泛函，只涉及有限次相加和相乘，所得矩阵变量函数在整个复矩阵空间上全纯。[Lean 源码 · 证明](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=37#L36)

### L41 PolyRep.zariski_dense_unitary

设复多项式 $P$ 在每个分量均酉的矩阵族上为零。任取矩阵族 $X$，写成 $X=A+iB$，其中 $A=(X+X^*)/2$、$B=(X-X^*)/(2i)$ 都是 Hermitian 矩阵族。考虑整函数

$$
F(s)=P\!\left(\exp\big(i(-sA+B)\big)\right),\qquad s\in\mathbb C.
$$

对实数 $s$，指数内矩阵是反 Hermitian 的，指数矩阵是酉的，所以 $F(s)=0$。一元恒等定理给出 $F(i)=0$，而 $i(-iA+B)=X$，故 $P(\exp X)=0$ 对所有 $X$ 成立。矩阵指数在零点的导数是恒等映射。由满射导数给出的开映射结论，$P$ 在单位阵附近为零。再用全纯恒等定理，$P$ 在整个矩阵空间为零。[满射导数消失引理](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSubmersionZero.lean#l30-eq_zero_of_submersion) · [Lean 源码 · 证明](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=47#L39)

### L49 PolyRep.posDef_cauchy_schwarz

若复矩阵 $M$ 正定，$\langle x,y\rangle_M=x^*My$ 定义内积。对此内积应用 Cauchy–Schwarz 并平方，得到 $|x^*My|^2\le\Re(y^*My)\Re(x^*Mx)$。[Lean 源码 · 证明](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=52#L49)

### L54 PolyRep.coe_weylNormSq

正定性给出 $\xi^*G_\kappa\xi$ 是非负实数。其虚部为零，因此把 $\|\xi\|_\kappa^2$ 嵌回复数就得到原二次型。[Lean 源码 · 证明](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=55#L54)

### L57 PolyRep.star_weylEval

每个标准子式乘积有整数系数，复共轭固定这些系数并保加法、乘法。因此 $\overline{e_\kappa(y)}=e_\kappa(\bar y)$。[Lean 源码 · 证明](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=58#L57)

### L62 PolyRep.weylNormSq_weylEval_permArray

设 $P$ 是任意行编号给出的置换阵列。它的坐标为实数，故评价向量也是实的。代入 Gram 公式得 $\|e_\kappa(P)\|_\kappa^2=K_\kappa(P,P)$。每个分量有 $P^{\mathsf T}P=I$，所有相关左上子式均为 $1$，故范数平方是 $1$。[核在置换阵上的值](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean#l59-polyrepeval_weylkernel_permarray) · [Lean 源码 · 证明](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=64#L60)

### L69 PolyRep.exists_toPoly_eq_hookNumber_smul

设 $R$ 为交换环，$u$ 是形状 $\kappa$ 的半不变多项式。写 $u=\sum_i c_i b_i^\kappa$，令 $F_\kappa=(\langle b_i^\kappa,b_j^\kappa\rangle_{\mathrm F})_{ij}$ 为整数 Fischer 配对矩阵，把它映到 $R$ 后取 $\zeta=F_\kappa c$。恒等式 $G_\kappa F_\kappa=H_\kappa I$ 给出 $G_\kappa\zeta=H_\kappa c$，因而 $\mathrm{toPoly}_\kappa(\zeta)=H_\kappa u$。这里 $H_\kappa$ 是钩数。[Gram 与 Fischer 配对](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean#l162-weylgram_mul_fockpairing) · [Lean 源码 · 证明](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=72#L66)

定义矩阵 $C$ 的第 $(p,q)$ 行为 $b_p^\kappa b_q^{\kappa'}$ 在标准基 $b_k^{\kappa+\kappa'}$ 中的整数坐标。半不变量相乘使形状相加，故此展开存在。对任意交换环取这些整数坐标的像。[定义](#l82-polyrepcomulmatrix)

### L82 PolyRep.comulMatrix

矩阵行由两个基指标 $(p,q)$ 标记，列由权重 $\kappa+\kappa'$ 的基指标 $k$ 标记。先在 $\mathbb Z$ 上将权重 $\kappa$ 的基多项式 $p$ 与权重 $\kappa'$ 的基多项式 $q$ 相乘。其积在权重 $\kappa+\kappa'$ 的空间中，由 `span_nablaBasis` 属于基组合映射的像。用该组合映射的选取逆函数读出第 $k$ 个整数系数，再将系数映入 $R$。基组合的单射性保证这些坐标唯一。 [Lean 源码](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=83#L82)

### L88 PolyRep.cm_mulVec_weylEval

将每个乘积的坐标展开评价于 $y$，得到 $(C e_{\kappa+\kappa'}(y))_{p,q}=b_p^\kappa(y)b_q^{\kappa'}(y)$。这就是 $C e_{\kappa+\kappa'}(y)=e_\kappa(y)\otimes e_{\kappa'}(y)$。[Lean 源码 · 证明](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=92#L85)

### L99 PolyRep.vecMul_comulMatrix_eq_iff

设 $R$ 是无限整环。对标准基坐标列 $a,b$，两多项式相乘并展开的坐标列等于 $C^{\mathsf T}(a\otimes b)$。所以坐标列 $x$ 等于此列，当且仅当 $x$ 所写出的多项式等于该乘积。Lean 将坐标写作行向量，先用 L88 得到任意点上的评价等式，再用无限整环上的多项式外延性及基的线性无关得到等价。[Lean 源码 · 证明](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=102#L96)

### L109 PolyRep.comulMatrix_isometry_and_equivariant

令 $R$ 为无限整环，$g$ 为同秩方阵族。先在评价向量 $e_{\kappa+\kappa'}(y)$ 上计算 $C^{\mathsf T}(G_\kappa\otimes G_{\kappa'})C$。右端的 $C$ 分出两个评价向量。分别乘 Gram 矩阵后，它们是核 $K_\kappa(\cdot,y)$、$K_{\kappa'}(\cdot,y)$ 的标准基坐标。左端的 $C^{\mathsf T}$ 对应乘这两个核。相同子式的幂指数相加，所得恰是 $K_{\kappa+\kappa'}(\cdot,y)$。这样得到等距等式。

同秩的 Schur 矩阵把 $e_\kappa(y)$ 送到 $e_\kappa(gy)$。因此先用 $C$ 再作用于两个因子，和先作形状 $\kappa+\kappa'$ 的作用再用 $C$，在每个评价向量上相同。线性映射由全部评价向量上的值决定，得到

$$
C^{\mathsf T}(G_\kappa\otimes G_{\kappa'})C=G_{\kappa+\kappa'},\qquad
(S_\kappa(g)\otimes S_{\kappa'}(g))C=C S_{\kappa+\kappa'}(g).
$$

[评价向量的外延性](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean#l32-polyrepext_weyleval) · [Lean 源码 · 证明](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=115#L104)

### L119 PolyRep.hasLeftInv_comulMatrix

对形状 $\kappa+\kappa'$ 的每个标准基乘积，按各块各高度把列分成指定数目的两组，分别得到形状 $\kappa$、$\kappa'$ 的子式乘积。两个因子都在整数半不变空间内，因而各自有整数标准基坐标。把这两个坐标列的张量交给 $C^{\mathsf T}$，结果是原基乘积的单位坐标列。每个单位坐标列都这样取得整数原像，取这些原像为列即给出 $C^{\mathsf T}$ 的整数右逆。转置即得 $C$ 的整数左逆。[Lean 源码 · 证明](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=122#L117)

### L127 weylNormSq_le_mul_of_toPoly_eq

设 $\mathrm{toPoly}_{\kappa+\kappa'}(\zeta)=\mathrm{toPoly}_\kappa(\xi)\mathrm{toPoly}_{\kappa'}(\eta)$。令 $M=G_\kappa\otimes G_{\kappa'}$、$v=\xi\otimes\eta$，则比较标准基坐标得到 $G_{\kappa+\kappa'}\zeta=C^{\mathsf T}Mv$。因 $C$ 的系数为实整数，$C^*=C^{\mathsf T}$，从而 $\|\zeta\|_{\kappa+\kappa'}^2=(C\zeta)^*Mv$。等距等式给出 $(C\zeta)^*M(C\zeta)=\|\zeta\|_{\kappa+\kappa'}^2$，张量配对给出 $v^*Mv=\|\xi\|_\kappa^2\|\eta\|_{\kappa'}^2$。代入 Cauchy–Schwarz 得

$$
\|\zeta\|_{\kappa+\kappa'}^4
\le \|\zeta\|_{\kappa+\kappa'}^2\|\xi\|_\kappa^2\|\eta\|_{\kappa'}^2.
$$

若左侧的范数平方为正就约去它，若为零则目标不等式由右端非负立即成立。[Lean 源码 · 证明](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=134#L124)

### L149 PolyRep.newRowOrder

对每一块，嵌入 $\iota:n\sqcup\{*\}\simeq N$ 指定原行和新增行。把新增行编号为 $i$，其余位置按原行的固定编号顺次填充。删去编号 $i$ 的位置得到原编号集合，这给出所需的双射。[Lean 源码 · 定义](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=151#L147)

### L155 PolyRep.branchVector

记 $P_{\mathrm{first}}$、$P_{\mathrm{last}}$ 为把新增行放在第一、最后位置的置换阵列。分支向量多项式定义为 $K_\gamma(\cdot,P_{\mathrm{first}})K_\kappa(\cdot,P_{\mathrm{last}})$。两个因子采用相同的矩阵块变量。[Lean 源码 · 定义](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=156#L153)

### L158 PolyRep.rowSubst_branchVector

对每个块 $\tau$，令 $s_\tau$ 缩放新增行，其他行保持不变。新增行在第一个核中排第一，每个出现的正高度子式都包含它，所以提出 $s_\tau^{\lambda_\tau^\gamma(0)}$，其中 $\lambda_\tau^\gamma(j)=\sum_{j<h<|N_\tau|}\gamma_\tau(h)$。新增行在第二个核中排最后，而相关高度严格小于 $|N_\tau|$，故第二核不变。取所有块的乘积便得到指定特征标。[置换阵核的行权](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean#l73-polyreprowsubst_weylkernel_permarray) · [Lean 源码 · 证明](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=162#L158)

### L168 PolyRep.exists_smul_weylKernel_mul_eq_toPoly

设 $p$ 为固定行编号，$f$ 为满足 $p_\tau(a)\le f_\tau(a)+1$ 的行编号。设 $\kappa'_\tau(h)=0$ 对 $h<q$，且在有效高度 $0<h<|n_\tau|$ 有 $\kappa_0=\gamma+\kappa'$。记 $P_f,P_p$ 为对应的置换阵列。目标是得到正整数 $c$ 和整向量 $\eta$，满足

$$
\mathrm{toPoly}_{\kappa_0}(\eta)
=c\,K_\gamma(\cdot,P_f)K_{\kappa'}(\cdot,P_p),
\qquad
c\le (L^L)^3\quad\text{若}\quad
\sum_\tau\sum_{q\le h<|n_\tau|}h\kappa_{0,\tau}(h)\le L.
$$

**把低列和高列分开。** 令 $\beta_\tau(h)=\gamma_\tau(h)$ 当 $0<h<\min(q,|n_\tau|)$，其余为零，令 $\alpha=\kappa_0-\beta$。原核乘积可写作 $K_\beta(\cdot,P_f)Q$，其中 $Q$ 是形状 $\alpha$ 的高列子式乘积。取 $c=H_\alpha$，其正性和上界由钩数引理给出，因为 $\alpha$ 的总盒数只取决于高列。L69 先给出整向量 $\zeta$，使 $\mathrm{toPoly}_{\kappa_0}(\zeta)=H_{\kappa_0}K_\beta Q$。[钩数上界](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean#l112-hooknumber_le) · [Lean 源码 · 分解](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=182#L168)

**确定张量的低列因子。** 写 $C=C_{\beta,\alpha}$。固定一块 $\tau$ 和一行 $a$，把这一行乘以 $2$。核乘积的行次数为 $w_a=\lambda_\tau^\gamma(f_\tau(a))+\lambda_\tau^{\kappa'}(p_\tau(a))$。$\mathrm{toPoly}$ 的对角作用相容性和单射性说明 $\zeta$ 的特征值是 $2^{w_a}$。由 $C$ 的等变性，$C\zeta$ 的任何非零坐标 $(i,j)$ 所对应的两个表格，其该行次数之和等于 $w_a$。

若 $\lambda_\tau^\beta(f_\tau(a))>0$，则 $f_\tau(a)\le q-2$，从而 $p_\tau(a)\le q-1$。两个编号都低于所有高列的高度，所以 $w_a=\lambda_\tau^\beta(f_\tau(a))+\lambda_\tau^\alpha(0)$。单个表格的一列至多使用某行一次，所以高列坐标 $j$ 在该行的次数至多是 $\lambda_\tau^\alpha(0)$。低列坐标 $i$ 在该行的次数遂至少为 $\lambda_\tau^\beta(f_\tau(a))$。当这个下界为零时也成立。

固定 $j$，令 $v_j$ 为 $C\zeta$ 在低列坐标上的切片。线性形式 $\phi_j(b)=\langle\mathrm{toPoly}_\beta(v_j),b\rangle_{\mathrm F}$ 在基 $b_i^\beta$ 上的值为 $H_\beta(v_j)_i$。前述行权条件和标准基的评价引理给出 $\phi_j(b_i^\beta)=\phi_j(K_\beta)e_\beta(P_f)_i$。因为 $K_\beta$ 自身也有整数基展开，$\phi_j(K_\beta)$ 是 $H_\beta$ 的整数倍。约去 $H_\beta>0$，得到 $C\zeta=e_\beta(P_f)\otimes a$，其中 $a$ 是整数列。[行次数上界](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean#l31-sum_tableauweight_le) · [标准基的评价引理](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean#l65-map_nablabasis_eq_mul_weyleval) · [Lean 源码 · 张量分解](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=194#L183)

**用整数左逆去掉多余的钩数。** 由 $C$ 的等距等式和坐标乘法，$\mathrm{toPoly}_{\kappa_0}(\zeta)=K_\beta\,\mathrm{toPoly}_\alpha(a)$。$K_\beta(P_f)=1$，故可在整数多项式环中约去非零的 $K_\beta$，得到 $\mathrm{toPoly}_\alpha(a)=H_{\kappa_0}Q$。与各高列基元 $b_j^\alpha$ 作 Fischer 配对，给出 $H_\alpha a_j=H_{\kappa_0}u_j$，其中 $u_j=\langle Q,b_j^\alpha\rangle_{\mathrm F}\in\mathbb Z$。因此 $H_\alpha C\zeta=H_{\kappa_0}(e_\beta(P_f)\otimes u)$。用 $C$ 的整数左逆 $D$，取 $\eta=D(e_\beta(P_f)\otimes u)$，得到 $H_\alpha\zeta=H_{\kappa_0}\eta$。应用 $\mathrm{toPoly}_{\kappa_0}$ 并约去 $H_{\kappa_0}>0$ 即得目标。[Fischer 配对读出坐标](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean#l135-fockpairing_topoly_nablabasis) · [Lean 源码 · 约去公因子](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=201#L195)

[Lean 源码](/?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean&view=source&end=201#L168)
