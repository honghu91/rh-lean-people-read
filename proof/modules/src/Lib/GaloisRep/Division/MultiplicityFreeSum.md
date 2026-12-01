# 自由权重、Frobenius 多项式与无重数表示

### L40 powMinor

给定 $m$ 个矩阵位置 $a_i$，构造一个 $m$ 阶矩阵，其第 $(i,j)$ 项为 $(y^j)_{a_i}$，其中 $0\le j<m$。powMinor 定义为此矩阵的行列式。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FDivision%2FMultiplicityFreeSum.lean&view=source#L40)

### L42 map_powMinor

代数同态逐项作用，与取矩阵幂相交换，故送出由 $\varphi(y)$ 的幂组成的同一子矩阵。再用同态与行列式相容。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FDivision%2FMultiplicityFreeSum.lean&view=source&end=43#L42)

### L48 FreeInts.inv_scalar_on_blocks

设 $e_i$ 为自由整数权重，$c$ 满射，$x$ 可逆，$m\le n+1$，且代入后的 $m$ 阶幂余子式都为零。令 $R=k[X_i:i\in\operatorname{Fin}n]$，$D=\operatorname{diag}(X_{c(a)})$，$Y=Dx$。$Y^j$ 的条目齐次次数为 $j$，故每个 $m$ 阶幂余子式的齐次次数为 $0+\cdots+(m-1)\le(n+1)^2$。自由性使同次数下不同单项式在代入 $X_i\mapsto T^{e_i}$ 后得到不同 Laurent 指数。因此代入后的消失推出原幂余子式全部消失。过渡到 $R$ 的分式域，行列式判据说明 $1,Y,\ldots,Y^{m-1}$ 线性相关，所以最小多项式的次数 $d<m$。 [自由整数权重](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean#l66-freeints) · [幂余子式与线性相关判据](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean#l71-minors_eq_zero_iff)

最小多项式为首一且整除特征多项式。用整闭性 IsIntegrallyClosed.eq_map_mul_C_of_dvd，将它提升为 $s\in R[U]$，并在 $R[U]$ 中写 $\chi_Y=sw$，其中两因子首一。$\chi_Y(0)=\pm\det(Y)$ 是非零常数乘一个单项式，所以 $s(0)=uX^\alpha$，其中 $u\in k^\times$。另一方面，$\chi_Y$ 在 $U$ 和各 $X_i$ 中的总次数至多为矩阵阶数，因为 $U I-Y$ 的每项次数至多为 $1$。总次数在非零多项式的积上相加，且至少为各自的 $U$ 次数。这些 $U$ 次数之和已等于矩阵阶数，故 $s$ 的总次数等于 $d$，得到 $|\alpha|\le d$。

由分式域的嵌入单射，$s(Y)=0$ 已在 $R$ 的矩阵中成立。对每个 $i$，用 $c$ 的满射性选 $a$ 使 $c(a)=i$。取等式的 $(a,a)$ 项模 $X_i$，每个正次矩阵幂的该行都有因子 $X_i$，所以 $s(0)$ 也被 $X_i$ 整除，即 $\alpha_i\ge1$。因此
$$
n\le|\alpha|\le d<m\le n+1,
$$
并且每个 $\alpha_i=1$。

写 $s(U)=s(0)+U s_1(U)$。将 $s(Y)=0$ 右乘 $x^{-1}$，得 $s(0)x^{-1}+s_1(Y)D=0$。在 $c(a)=c(b)=i$ 的块内，$s_1(Y)$ 的正次矩阵幂部分右乘 $D$ 后的 $(a,b)$ 项被 $X_i^2$ 整除，故其 $X^\alpha$ 系数为零。剩下的 $s_1(0)D$ 在该块的非对角项为零，所有对角项相同。比较 $X^\alpha$ 系数并除以 $u$，即得 $x^{-1}$ 在该块非对角项为零且各对角项相等。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FDivision%2FMultiplicityFreeSum.lean&view=source&end=84#L48)

### L89 rank_eq_and_charpoly_eq

设 $r$ 连续，像在系数域上的线性张成包含所有对角矩阵。假设在多数 Frobenius 处，次数为 $n>0$ 的首一多项式 $P_y$ 消去 $r(y.\mathrm{frob})$。又假设含自由整数族 $e_i$ 的权重 $\kappa_a$ 满足一参数条件：对在 $Qr(g)$ 的单位邻域上消失的任意多项式，代入 $\operatorname{diag}(T^{\kappa_a})Q$ 后也消失。将 $r(g)$ 扩标量后以 $Q$ 共轭，记 $A_g=Qr(g)Q^{-1}$。若次数小于 $m$ 的非零多项式消去 $r(g)$，则 $1,A_g,\ldots,A_g^{m-1}$ 线性相关，所以所有 $m$ 阶幂余子式均为零。余子式连续。用 $m=n+1$ 时，它们在多数 Frobenius 处消失，故由稠密性和闭性在全群消失。 [多数 Frobenius 的稠密性](/proof/notes?file=src%2FLib%2FClassField%2FChebotarev%2FFrobeniusFilter.lean#l78-dense_of_mostfrobenii)

更一般地，若 $m$ 阶幂余子式在 $x$ 的邻域上均为零，则在 $g=1$ 附近，将每个余子式视为 $Qr(g)$ 的多项式，右边固定乘 $r(x)Q^{-1}$，得到 $A_{gx}$ 的余子式。题设的一参数条件将这个消失关系传给 $\operatorname{diag}(T^{\kappa_a})A_x$。先取 $m=n+1$、$x=1$。自由性使 $e_i$ 两两不同。给每个 $e_i$ 选一个指标 $l_i$ 实现该权重。若某个 $\kappa_a$ 不在这些权重中，用 $a$ 和各 $l_i$ 的对角位置作余子式，会得到 $n+1$ 个两两不同的 $T$ 幂的 Vandermonde 行列式，非零，矛盾。于是 $\kappa=e\circ c$，且 $c:N\to\operatorname{Fin}n$ 满射。

对每个 $x$ 用 $m=n+1$ 的逆矩阵分块引理。将 $x$ 换成 $x^{-1}$ 后，$A_x$ 在 $c$ 的每块内非对角项为零、对角项相同。这些是线性条件，所以也适用于 $QE_{tt}Q^{-1}$，因为 $E_{tt}$ 在原表示的像的线性张成中。若同一块含 $a\ne b$，则每个 $t$ 都有 $Q_{at}(Q^{-1})_{tb}=0$。若 $Q_{at}=0$，共轭矩阵的 $(a,a)$ 项为零。否则 $(Q^{-1})_{tb}=0$，故 $(b,b)$ 项为零，由两对角项相等得 $(a,a)$ 项也为零。对 $t$ 求和得到 $1=0$。所以 $c$ 双射，$|N|=n$。 [逆矩阵在各权重块上为标量](/proof/notes?file=src%2FLib%2FGaloisRep%2FDivision%2FMultiplicityFreeSum.lean#l48-freeintsinv_scalar_on_blocks)

所有 $n$ 阶幂余子式同时为零的集合闭且无内点。若它含非空开集，取其中的 $x$，由邻域传递和逆矩阵分块引理的 $m=n$ 情形推出 $n<n$。故补集稠密且开。对多数 Frobenius 条件中的每个非空开集，先缩至假设在其中除有限多个素位外都成立的非空开子集，再与该补集相交。在保留的 Frobenius 处，$P_y$ 和特征多项式都是 $n$ 次首一且消去矩阵，所以它们的差也消去矩阵。若差非零，其次数小于 $n$，会迫使所有 $n$ 阶幂余子式为零，矛盾。因此两多项式在多数 Frobenius 处相同。 [多数 Frobenius 的滤子定义](/proof/notes?file=src%2FLib%2FClassField%2FChebotarev%2FFrobeniusFilter.lean#l51-mostfrobenii) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FDivision%2FMultiplicityFreeSum.lean&view=source&end=124#L89)

### L134 AlgHeckeChar.baseChange

定义有限阿代尔特征为 $\omega$ 与阿代尔范数的复合，定义嵌入 $\sigma$ 处的指数为 $n_{\sigma|_{K_0}}$。范数连续，故开核的原像仍开。范数将主阿代尔送到元素范数的主阿代尔。对每个 $s:K_0\to\mathbb C$，Algebra.norm_eq_prod_embeddings 将 $s(N_{E/K_0}x)$ 展开为所有延伸 $s$ 的 $\sigma(x)$ 的乘积。按 $s$ 的纤维整理主阿代尔公式，得到 $\prod_\sigma \sigma(x)^{-n_{\sigma|_{K_0}}}$，即所需代数条件。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FDivision%2FMultiplicityFreeSum.lean&view=source&end=141#L134)

### L143 continuous_cycCharIn

圆分特征连续。沿 $\mathbb Z_\ell$ 到系数域的连续结构映射在单位群上复合，得到 continuous_cycCharIn。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FDivision%2FMultiplicityFreeSum.lean&view=source&end=144#L143)

### L149 exists_twist_algHeckeChar

设 $n_\tau$ 是代数 Hecke 特征 $\omega$ 的无穷型。取各嵌入处指数均为 $d$ 的范数特征 $\eta=|\cdot|^d$，令 $\theta=\omega/\eta$，以 $\nu=\chi_{\mathrm{cyc}}^d\theta_{\mathrm{avatar}}$ 扭转 $\rho$。因两个特征和 $\rho$ 连续，所得表示连续。若 $\omega$ 在 $w$ 不分歧且在诱导 $w$ 的嵌入处指数均为 $d$，则 $\theta$ 在这些嵌入处指数为零，且仍不分歧。它在局部一致化元的值是 $q_w^d c$，其中 $c$ 是 $\omega$ 在该一致化元的值。零权公式和不分歧球面条件给出其 avatar 的良好性、跳数及 Frobenius 线性消去式。圆分扭转在 $\ell$ 外的惯性群上平凡，在 $\ell$ 上方保持晶体性，并将跳数减 $d$。所以 $\nu$ 的跳数为 $-(n_\tau-d)-d=-n_\tau$。 [零权 avatar 的局部相容性](/proof/notes?file=src%2FLib%2FPadicHodge%2FCharacters%2FLocalCharacters.lean#l63-avatarcompatat_of_type_eq_zero) · [不分歧角色的球面条件](/proof/notes?file=src%2FLib%2FPadicHodge%2FCharacters%2FLocalCharacters.lean#l74-avatarcompatatsphericalclause_of_unramified)

对几何 Frobenius，$\ell$ 外的圆分因子为 $q_w^{-d}$。在 $\ell$ 上方，从 $\nu$ 作 $-d$ 次圆分扭转得到 $\theta_{\mathrm{avatar}}$。Weil 算子的扭转缩放公式和指标 $m$ 满足 $\ell^m=q_w$，故从 $\theta_{\mathrm{avatar}}$ 回到 $\nu$ 同样除以 $q_w^d$。于是 $X-\iota_\ell(c)$ 在 PolyKillsAt 的两个条件中均消去相应的 $\nu$ 作用。令 $P_{\rm new}$ 为 $t_j$ 所给的 Hecke 多项式，$P_{\rm old}$ 由旧系数 $t_j c^{-j}$ 给出。逐项有 $P_{\rm new}(\iota_\ell(c)X)=\iota_\ell(c)^a P_{\rm old}(X)$。对局部条件应用扭转引理，把良好性传到扭转表示，按 $-n_\tau$ 平移跳数，并用该恒等式证明 $P_{\rm new}$ 的消去性质。 [Weil 算子的圆分扭转公式](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean#l163-linearfrob_twist_cyclotomicgp) · [局部条件在扭转下的传递](/proof/notes?file=src%2FLib%2FPadicHodge%2FCharacters%2FUnramifiedPeriods.lean#l81-local_clauses_twist) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FDivision%2FMultiplicityFreeSum.lean&view=source&end=178#L149)

### L186 exists_rep_span_diagonal

为每个嵌入 $\tau$ 取题设表示 $\rho_\tau$。它们直和的迹满足伪特征关系，故可取同迹且迹配对非退化的表示 $\sigma$，它由迹的连续性知连续。Wedderburn 分解把 $\sigma$ 写成 $f\circ s$，其中 $s$ 的像张成有限个矩阵代数的积。取该积中每个简单块仅出现一次的标准分块作用 $f'$，置 $r=f'\circ s$。对角矩阵单位在 $f'$ 下的秩为 $1$，在 $f$ 下是非零幂等元，故秩至少为 $1$。矩阵积的收缩引理给 $B,C$，满足 $CB=1$ 及 $\sigma(g)B=Br(g)$。由 $r(g)=C\sigma(g)B$ 得连续性。因 $s$ 的像张成整个积，$r$ 的线性张成是标准分块对角代数，包含所有对角矩阵。 [由伪特征构造表示](/proof/notes?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean#l140-exists_rep_of_pseudo) · [Wedderburn 分解](/proof/notes?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean#l105-exists_wedderburn) · [矩阵积表示的收缩](/proof/notes?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean#l85-exists_pimat_retract)

在滤子中选各 $\rho_\tau$ 的条件同时成立的位，并固定上方的 $A$。对单点指标集的常值网应用迹极限引理，权重均取 $1$。迹极限条件由 $\sigma$ 的迹等于各 $\rho_\tau$ 的迹之和给出。每个 $J(\tau)$ 中的跳数在对应 $\rho_\tau$ 中重数非零，故重数总和非零。该引理使 $\sigma$ 良好、具有这些跳数，且被共同多项式 $P_w$ 消去。用收缩引理把有限型和消去条件传到 $r$。有限型加上同样传下来的非分歧惯性条件，给出 $r$ 的良好性。 [迹极限下的局部条件](/proof/notes?file=src%2FLib%2FPadicHodge%2FLimit%2FLocalLimit.lean#l25-local_clauses_of_trace_limit) · [收缩表示的局部条件](/proof/notes?file=src%2FLib%2FPadicHodge%2FCharacters%2FUnramifiedPeriods.lean#l43-local_clauses_of_retract)

若某跳数在 $r$ 中重数为零，则 $\sigma$ 中该跳数的每个 Hodge–Tate 映射沿任一从标准分块表示到 $\sigma$ 的交织映射拉回，都为零。这些交织映射的像张成 $\sigma$ 的空间。记第 $i$ 块的矩阵单位为 $E^i_{ab}$。对任意向量 $w$，令从第 $i$ 个标准块出发的交织映射把第 $b$ 个基向量送到 $f(E^i_{b0})f(E^i_{0a})w$，在其他块为零。矩阵单位的乘法验证交织性。它在第 $a$ 个基向量处的值为 $f(E^i_{a0})f(E^i_{0a})w=f(E^i_{aa})w$。对 $i,a$ 求和得 $w$，因对角矩阵单位之和为 $1$。故 $\sigma$ 中同一跳数的 Hodge–Tate 映射都为零。取逆否，在 $\sigma$ 中出现的跳数一定在 $r$ 中出现。由此连同良好性与 $P_w$ 的消去式得到 SphericalClause。 [跳数为零的刻画](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FJumps.lean#l104-jump_eq_zero_iff) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FDivision%2FMultiplicityFreeSum.lean&view=source&end=218#L186)
