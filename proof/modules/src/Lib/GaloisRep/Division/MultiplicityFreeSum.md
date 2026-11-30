# 自由权重、Frobenius 多项式与无重数表示

### L40 powMinor

给定 $m$ 个矩阵位置 $a_i$，构造一个 $m$ 阶矩阵，其第 $(i,j)$ 项为 $(y^j)_{a_i}$，其中 $0\le j<m$。powMinor 定义为此矩阵的行列式。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FDivision%2FMultiplicityFreeSum.lean&view=source#L40)

### L42 map_powMinor

代数同态逐项作用，与取矩阵幂相交换，故送出由 $\varphi(y)$ 的幂组成的同一子矩阵。再用同态与行列式相容。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FDivision%2FMultiplicityFreeSum.lean&view=source&end=43#L42)

### L48 FreeInts.inv_scalar_on_blocks

令 $R=k[X_i:i\in\operatorname{Fin}n]$，$D=\operatorname{diag}(X_{c(a)})$，$Y=Dx$。矩阵幂 $Y^j$ 的各项齐次次数为 $j$，故每个 $m$ 阶幂余子式齐次次数为 $0+\cdots+(m-1)$。此次数因 $m\le n+1$ 而不超过 $(n+1)^2$。在该次数下，FreeInts 保证单项式代入 $X_i\mapsto T^{e_i}$ 后，原来不同的指数向量有不同的 Laurent 指数。因此题设中代入后的消失意味着原余子式全为零。对 $R$ 的分式域应用 minors_eq_zero_iff，$1,Y,\ldots,Y^{m-1}$ 线性相关，故最小多项式次数 $d<m$。

最小多项式为首一且整除特征多项式。用整闭性 IsIntegrallyClosed.eq_map_mul_C_of_dvd，将它提升为 $s\in R[U]$，并在 $R[U]$ 中写 $\chi_Y=sw$，其中两因子首一。$\chi_Y(0)=\pm\det(Y)$ 是非零常数乘一个单项式，所以 $s(0)=uX^\alpha$，其中 $u\in k^\times$。另一方面，$\chi_Y$ 在 $U$ 和各 $X_i$ 中的总次数至多为矩阵阶数，因为 $U I-Y$ 的每项次数至多为 $1$。总次数在非零多项式的积上相加，且至少为各自的 $U$ 次数。这些 $U$ 次数之和已等于矩阵阶数，故 $s$ 的总次数等于 $d$，得到 $|\alpha|\le d$。

由分式域的嵌入单射，$s(Y)=0$ 已在 $R$ 的矩阵中成立。对每个 $i$，用 $c$ 的满射性选 $a$ 使 $c(a)=i$。取等式的 $(a,a)$ 项模 $X_i$，每个正次矩阵幂的该行都有因子 $X_i$，所以 $s(0)$ 也被 $X_i$ 整除，即 $\alpha_i\ge1$。因此
$$
n\le|\alpha|\le d<m\le n+1,
$$
并且每个 $\alpha_i=1$。

写 $s(U)=s(0)+U s_1(U)$。将 $s(Y)=0$ 右乘 $x^{-1}$，得 $s(0)x^{-1}+s_1(Y)D=0$。在 $c(a)=c(b)=i$ 的块内，$s_1(Y)$ 的正次矩阵幂部分右乘 $D$ 后的 $(a,b)$ 项被 $X_i^2$ 整除，故其 $X^\alpha$ 系数为零。剩下的 $s_1(0)D$ 在该块的非对角项为零，所有对角项相同。比较 $X^\alpha$ 系数并除以 $u$，即得 $x^{-1}$ 在该块非对角项为零且各对角项相等。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FDivision%2FMultiplicityFreeSum.lean&view=source&end=84#L48)

### L89 rank_eq_and_charpoly_eq

将 $r(g)$ 扩标量后以 $Q$ 共轭，记为 $A_g=Qr(g)Q^{-1}$。若次数小于 $m$ 的非零多项式杀掉 $r(g)$，系数给出 $1,A_g,\ldots,A_g^{m-1}$ 的非平凡线性关系，故所有 $m$ 阶幂余子式都消失。这些余子式是连续函数。对 $m=n+1$，按题设它们在多数 Frobenius 处消失，由 dense_of_mostFrobenii 及闭性，它们对全群消失。

更一般地，若 $m$ 阶幂余子式在 $x$ 的邻域上均为零，则在 $g=1$ 附近，将每个余子式视为 $Qr(g)$ 的多项式，右边固定乘 $r(x)Q^{-1}$，得到 $A_{gx}$ 的余子式。题设的一参数条件将这个消失关系传给 $\operatorname{diag}(T^{\kappa_a})A_x$。先取 $m=n+1$、$x=1$。自由性使 $e_i$ 两两不同。给每个 $e_i$ 选一个指标 $l_i$ 实现该权重。若某个 $\kappa_a$ 不在这些权重中，用 $a$ 和各 $l_i$ 的对角位置作余子式，会得到 $n+1$ 个两两不同的 $T$ 幂的 Vandermonde 行列式，非零，矛盾。于是 $\kappa=e\circ c$，且 $c:N\to\operatorname{Fin}n$ 满射。

对每个 $x$ 在 $m=n+1$ 应用 L48。将 $x$ 换成 $x^{-1}$ 后，$A_x$ 在 $c$ 的每个块上非对角项为零、对角项相等。这些是线性条件，所以也适用于 $Q E_{tt}Q^{-1}$，因为 $E_{tt}$ 按题设在 $r$ 的像的线性张成中。若 $a\ne b$ 落在同一块，则每个 $t$ 都满足 $Q_{at}(Q^{-1})_{tb}=0$。若 $Q_{at}=0$，其 $(a,a)$ 项为零。若该值非零，则 $(Q^{-1})_{tb}=0$，故 $(b,b)$ 项为零，再由两对角项相等得到 $(a,a)$ 项为零。对 $t$ 求和得到 $1=0$，矛盾。故 $c$ 双射，$|N|=n$。

最后，所有 $n$ 阶余子式同时消失的集合为闭集，且不含非空开集。否则选开集内 $x$，由邻域传递和 L48 在 $m=n$ 得 $n<n$。故其补集稠密且开。对 mostFrobenii 的每个非空开集，先缩到题设的 Frobenius 条件生效的非空子开集，再与这一补集相交。对保留下来的 Frobenius，$P_y$ 与特征多项式同为 $n$ 次首一且均杀掉矩阵。差若非零则次数小于 $n$，迫使所有 $n$ 阶余子式消失，矛盾。所以差为零，其成立范围满足 mostFrobenii 的定义。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FDivision%2FMultiplicityFreeSum.lean&view=source&end=124#L89)

### L134 AlgHeckeChar.baseChange

定义有限阿代尔特征为 $\omega$ 与阿代尔范数的复合，定义嵌入 $\sigma$ 处的指数为 $n_{\sigma|_{K_0}}$。范数连续，故开核的原像仍开。范数将主阿代尔送到元素范数的主阿代尔。对每个 $s:K_0\to\mathbb C$，Algebra.norm_eq_prod_embeddings 将 $s(N_{E/K_0}x)$ 展开为所有延伸 $s$ 的 $\sigma(x)$ 的乘积。按 $s$ 的纤维整理主阿代尔公式，得到 $\prod_\sigma \sigma(x)^{-n_{\sigma|_{K_0}}}$，即所需代数条件。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FDivision%2FMultiplicityFreeSum.lean&view=source&end=141#L134)

### L143 continuous_cycCharIn

圆分特征连续。沿 $\mathbb Z_\ell$ 到系数域的连续结构映射在单位群上复合，得到 continuous_cycCharIn。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FDivision%2FMultiplicityFreeSum.lean&view=source&end=144#L143)

### L149 exists_twist_algHeckeChar

记 $n_\tau$ 为 $\omega$ 的无穷型。在 IsHeckeOfType.toAlgebraic 中用平凡的单位型特征，取所有嵌入指数为 $d$，得到范数特征 $\eta=|\cdot|^d$。设 $\theta=\omega/\eta$，并用 $\nu=\chi_{\mathrm{cyc}}^d\theta_{\mathrm{avatar}}$ 扭转 $\rho$。两个特征和 $\rho$ 连续，故乘积表示连续。若 $w$ 满足题设，$\theta$ 在诱导 $w$ 的嵌入处指数为零且非分歧，局部素元处的值是 $q_w^d c$。用 avatarCompatAt_of_type_eq_zero 和 sphericalClause_of_unramified 得到其良好性、跳数及 Frobenius 线性消去式。圆分扭转在 $\ell$ 外的惯性群平凡，在 $\ell$ 上方保持晶体性，并将跳数减 $d$。故 $\nu$ 的跳数为 $-(n_\tau-d)-d=-n_\tau$。

对几何 Frobenius，$\ell$ 外的圆分因子为 $q_w^{-d}$。在 $\ell$ 上方，将 $\theta_{\mathrm{avatar}}$ 看成 $\nu$ 的 $-d$ 次圆分扭转，linearFrob_twist_cyclotomicGp 给出对应的 Weil 算子缩放。此处 Weil 指标 $m$ 满足 $\ell^m=q_w$，所以从 $\theta_{\mathrm{avatar}}$ 回到 $\nu$ 同样除去 $q_w^d$。由此 $X-\iota_\ell(c)$ 在 PolyKillsAt 的两个条件中都杀掉相应的 $\nu$ 作用。令 $P_{\rm new}$ 为由 $t_j$ 得到的 Hecke 多项式，$P_{\rm old}$ 为原多项式。由定义逐项有 $P_{\rm new}(\iota_\ell(c)X)=\iota_\ell(c)^a P_{\rm old}(X)$。应用 local_clauses_twist，把良好性传给扭转表示，按 $-n_\tau$ 平移跳数，并以此多项式恒等式得到 $P_{\rm new}$ 的消去性质。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FDivision%2FMultiplicityFreeSum.lean&view=source&end=178#L149)

### L186 exists_rep_span_diagonal

为每个嵌入 $\tau$ 选题设的表示 $\rho_\tau$。它们的直和给出的迹满足伪特征关系。由 exists_rep_of_pseudo 取同迹且迹配对非退化的表示 $\sigma$，它由 continuous_of_trace 连续。用 exists_wedderburn 将 $\sigma$ 写为 $f\circ s$，其中 $s$ 的像张成有限个矩阵代数的积。令 $f'$ 为积的标准分块对角作用，每个简单块出现一次，取 $r=f'\circ s$。在每个块的一个对角矩阵单位上，$f'$ 的秩为 $1$，而 $f$ 的像为非零幂等元，秩至少为 $1$。由 exists_piMat_retract 得到矩阵 $B,C$，满足 $CB=1$ 和 $\sigma(g)B=Br(g)$。于是 $r(g)=C\sigma(g)B$ 连续。由 $s$ 的张成性质，$r$ 的线性张成包含标准分块对角代数，尤其包含全部对角矩阵。

现在固定滤子中各 $\rho_\tau$ 的条件同时成立的位，并固定上方的一个 $A$。对 单点指标集上的常值网使用 local_clauses_of_trace_limit，权重都取 $1$。迹极限恒等式就是 $\sigma$ 的迹等于各 $\rho_\tau$ 的迹之和。对给定 $\tau$，$J(\tau)$ 中出现的跳数在对应 $\rho_\tau$ 中有非零重数，故全部重数之和非零。该引理给出 $\sigma$ 的良好性、这些跳数的出现，以及共同多项式 $P_w$ 的消去性质。再用 local_clauses_of_retract，把有限型及消去式传给 $r$。由 isGoodAt_iff，有限型加上同样从 $\sigma$ 传下来的惯性群多项式 $X-1$ 的消去式，使 $r$ 良好。

为把跳数的出现传给 $r$，设某给定跳数在 $r$ 中为零。由 jump_eq_zero_iff，$\sigma$ 中同一跳数的任一 Hodge–Tate 映射，沿任意从标准分块表示到 $\sigma$ 的交织映射拉回后都为零，这是 hodgeTateMaps.pull。这样的交织映射的像张成 $\sigma$ 的空间。实则记第 $i$ 块的矩阵单位为 $E^i_{ab}$。对任何向量 $w$，取由 $f(E^i_{0a})w$ 确定的从第 $i$ 个标准块出发的交织映射，其在第 $a$ 个基向量处的值为 $f(E^i_{a0})f(E^i_{0a})w=f(E^i_{aa})w$。对 $i,a$ 求和得到 $w$，因为对角矩阵单位之和为 $1$。故 $\sigma$ 中的任一此类 Hodge–Tate 映射都为零。取逆否，$\sigma$ 中出现的跳数必在 $r$ 中出现。连同良好性和 $P_w$ 的消去式，得到所求 SphericalClause。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FDivision%2FMultiplicityFreeSum.lean&view=source&end=218#L186)
