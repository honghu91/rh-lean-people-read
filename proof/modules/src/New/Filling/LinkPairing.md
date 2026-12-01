# 链接格的判别式与不同链接之间的估计

设 $X$ 由各向同性框架向量 $e_0,\ldots,e_{o-1}$ 张成，令 $F=(e_0,\ldots,e_{o-1},z)$，$z$ 的自配对为 $-N$，$n=o+1$。写 $J$ 为全空间的 Hermitian 形式，$T=\operatorname{diag}(1,\ldots,1,-N)$ 为中间空间 $X_0\oplus Ez$ 的形式。链接 $\Lambda_\gamma$ 由同时在 $X^\perp$ 和 $(\gamma X)^\perp$ 中的向量给出，取该向量与其 $\gamma^{-1}$ 像的中间坐标作为一对。记 $H=T\oplus(-T)$、$L=\mathrm{zFormPair}(T)$、$Q=\frac12(T\oplus T)+N^{-1}L^*L$。链接是 $H$ 下的自正交子空间，$Q$ 在所有无穷位正定。 [数学证明 · 链接的构造和自正交性](/proof/notes?file=src%2FNew%2FFilling%2FStableCells.lean#l71-mem_link_iff_orthogonal) · [数学证明 · 链接上的正定度量](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l106-fillinglinkmetric_posdef)

对有限阿代尔标量 $a$，写 $[a]$ 为广义指数。对有理 $a$ 有 $[a_f]=|\operatorname{Nm}_{E/\mathbb Q}(a)|$，特别地 $[N]=N^{2f}$。对有理列矩阵 $v$ 及有限位可逆换基 $e$，写 $\Delta(v,e)=|\operatorname{Nm}(\det(v^*Qv))|[\det e]^2$。记 $D=\mathrm{minorNorm}(j,\gamma)>0$，它是 $Z(\gamma)=F^*J\gamma F$ 的前 $j$ 阶主子式的绝对域范数，最高层 $j=n$ 时另除以 $N^{2f}$。 [引用引理 · 广义指数与域范数](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean#l22-genindex_algebramap "从这组定义或引理的第一条中文小节开始") · [数学证明 · 链接格的平方判别式](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l64-fillinglinkdiscsq) · [数学证明 · 主子式范数的归一化](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l361-fillingminornorm)

整提升所用的 Jacobi 恒等式可以通过对同一个带边矩阵采用两次不同的分块消元得到。 [数学证明 · 有限阿代尔格的正交补判别式](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean#l76-fillingjacobi_perp_discriminant)

## 带边 Gram 行列式与整提升

### L25 Filling.HasLevel.abs_norm_bordered_det

设 $\gamma$ 有层 $j$，令 $m=\min(j,o)$。选列

$$
P=(e_a:\ a<o;\ \gamma e_a:\ a<m;\ e_a^*:\ m\le a<o;\ z,\gamma z).
$$

在 $P^*JP$ 上给对偶列 $e_a^*$ 以及 $z,\gamma z$ 加入对角项 $N$，记所得矩阵为 $\mathcal M$。重排两组列，第一组是 $F$，第二组依框架指标排列为 $\gamma e_a$ 或 $e_a^*$，以及末列 $\gamma z$。第一组的自 Gram 块为零，因为加入的 $N$ 消去了 $z$ 的 $-N$。第二组与第一组的交叉块 $A$ 来自 $Z(\gamma^{-1})$。具体地，先保留指标小于 $j$ 的行，再以相应单位行补齐，然后把末行换成 $Z(\gamma^{-1})$ 的末行。交换两组列后 $\mathcal M$ 成为以 $A$ 和 $A^*$ 为对角块的块三角矩阵。因此 $[\det\mathcal M_f]=|\operatorname{Nm}(\det A)|^2$。 [数学证明 · 补齐主子式的矩阵](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l318-fillingpaddedleading) · [Lean 源码 · 重排 Gram 块并分解行列式](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=41#L25)

若 $j=n$，则 $A=Z(\gamma^{-1})$，由最高层的归一化得 $|\operatorname{Nm}(\det A)|=N^{2f}D$。若 $j\le o$，令 $B=P_j(Z(\gamma^{-1}))$ 为换末行前的矩阵。按行列式对末行的线性性，

$$
\det A=\det B\cdot (Z(\gamma^{-1})B^{-1})_{oo}.
$$

设 $y=B^{-1}\mathbf e_o$，则 $y_o=1$。共有框架向量引理给出 $Fw=\gamma^{-1}Fy$。两边自配对相等，故 $w_o\bar w_o=1$。与 $F$ 配对得到 $Z(\gamma^{-1})y=-Nw_o\mathbf e_o$，所以末行替换因子的绝对范数为 $N^{2f}$。又 $|\operatorname{Nm}(\det B)|=D$，两种情形均得到 $[\det\mathcal M_f]=(N^{2f}D)^2$。 [数学证明 · 从补齐矩阵的逆列获得共有向量](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l413-fillinghaslevelexists_shared_frame_vector) · [数学证明 · 比较共有向量的自配对](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l201-fillingstar_mul_last_eq_of_frameimage_eq) · [Lean 源码 · 按层计算交叉块的行列式](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=50#L42)

[Lean 源码](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=50#L25)

### L55 Filling.exists_lifts_linkDiscSq_le

设 $\gamma$ 有层 $j$，其有限位相对位置 $K=h_c^{-1}\gamma_f h_{c'}$ 属于标准整稳定子。写 $I(K)=\mathrm{xRowsIndex}(j,K)$、$J_s(K)=\mathrm{saturationIndex}(K)$。对任一有理基矩阵 $v$ 张成 $\Lambda_\gamma$，要构造有限位换基 $e$，使 $v_f e$ 有整提升，且 $\Delta(v,e)(I(K)I(K^{-1})J_s(K))^2\le D^2$。

令 $s=(e_a^*:m\le a<o)$，$p=(z,\gamma z)$，$h=o-m$。先选有理矩阵 $U=(U_s,U_v)$，列都与 $X$ 和 $\gamma X$ 正交，且

$$
s^*JU=(I_h,0),\qquad \mathrm{linkMatrix}(\gamma)U=(0,v).
$$

第二组先任取 $v$ 各列的有理提升，第一组以零向量开始。对每列加一个共有框架向量来调整在 $e_a$（$a\ge m$）上的坐标。若 $m<o$，逆元的正常形允许任意指定这些系数以及 $z$ 系数 $0$。共有向量在两边的 $z$ 系数范数相等，所以另一边的 $z$ 系数也为零。它对两个各向同性框架都正交，且其链接为零。故调整得到所需两式。由这两式与 $v$ 的满列秩，$U$ 有左逆。 [数学证明 · 用正常形指定共有向量的尾系数](/proof/notes?file=src%2FNew%2FFilling%2FStableCells.lean#l38-fillingexists_frameimage_eq_of_isnormalform) · [Lean 源码 · 构造两组正交提升](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=73#L55)

在类 $c$ 的格坐标中，用块上三角矩阵 $\begin{pmatrix}a&z_0\\0&e\end{pmatrix}$ 将 $U_f$ 的新列本原化。两组新列均为整列，第二组的链接是 $v_f e$，这就构造了整提升。记 $F_j=(e_a:a<o;\gamma e_a:a<m)$，$i_F$ 为 $F_j$ 在类格坐标中生成的整列格在其饱和格中的指数。$F_j$ 的整列、刚构造的本原列互相正交，而且列数相加是 $k+2o+1$。所以可对 $F_j$ 和附加列 $(s,p)$ 使用正交补的 Jacobi 判别式恒等式。记 $B=(s,p)^*JU$，则

$$
U^*JU+N^{-1}B^*B=
\begin{pmatrix}N^{-1}I_h&0\\0&v^*Qv\end{pmatrix}.
$$

这里 $U^*JU$ 来自两端中间配对的平均，$p^*JU$ 是链接的 $L$ 值，$s^*JU$ 由上一步固定。Jacobi 式左端的修正 Gram 指数因此为 $[N]^{-h}[\det a]^2\Delta(v,e)$，另乘 $i_F^2[N]^{h+2}$。右端由上一条为 $[N]^2D^2$。消去 $[N]^2$ 就得到

$$
\Delta(v,e)([\det a]i_F)^2=D^2.
$$

[引用引理 · 三角换基本原化](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean#l60-exists_isprimitivematrix_mul_fromblocks) · [引用引理 · Jacobi 正交补判别式恒等式](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean#l76-fillingjacobi_perp_discriminant) · [数学证明 · 链接配对与提升的 Gram 矩阵](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l125-fillinggram_linkmatrix_mul) · [Lean 源码 · 代入本原格基及修正块](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=94#L74) · [Lean 源码 · 展开修正 Gram 的分块](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=122#L118)

还需估计两个指数。第一组 $U_s$ 的高位 $X$ 坐标为单位阵，所以 $a$ 由本原列的对应坐标读出，是整矩阵，$[\det a]$ 是其整列格的指数。由于 $U_s$ 是共有的各向同性框架向量，对 $\gamma F$ 的配对为零。故 $Z(K)$ 的共轭转置在高位对应的列可由低位列线性表示，系数来自 $-U_s$ 的低位 $X$ 坐标。这个表示把整坐标格满射到高位列给出的相对商。由于 $U_s a$ 在类格中整，$a$ 的整列格被送入低位列格。因此 $I(K)$ 整除 $[\det a]$。 [数学证明 · 正交提升的框架配对公式](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l425-fillingxrows_conjtranspose_mul_eq) · [引用引理 · 由格映射得到相对指数的整除](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean#l31-fillingsubmoduleindex_dvd_of_le "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 用第一组本原列控制 $I(K)$](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=104#L95)

对所有各向同性框架列 $(e_a,\gamma e_a)_{a<o}$，与 $F$ 配对把整列格映到 $Z(K^{-1})$ 的共轭前 $o$ 行生成的格，把 $F_j$ 的整列格映到相应低位子格。故完整框架列格相对 $F_j$ 列格的指数是 $I(K^{-1})$ 的倍数。另一方面，所有框架列都与本原提升列组正交，Jacobi 引理的正交补结论说明其有限位跨度等于 $F_j$ 的跨度。将两级相对指数相乘，得 $I(K^{-1})J_s(K)$ 整除 $i_F$。两项整除的右端为正，因此 $w=I(K)I(K^{-1})J_s(K)>0$、$w\le[\det a]i_F$。代入判别式恒等式即得 $\Delta(v,e)w^2\le D^2$。 [数学证明 · 前导行格的指数与饱和指数](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l341-fillingxrowsindex) · [Lean 源码 · 通过完整框架的饱和格比较两级指数](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=117#L105)

[Lean 源码](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=122#L55)

### L130 Filling.HasIntegralLifts.exists_isIntMatrix

设某链接列矩阵 $M$ 有整提升，即存在与 $X,\gamma X$ 正交的有理列 $t$，以及有限位系数矩阵 $w$，使 $M=(\mathrm{linkMatrix}(\gamma)t)_f w$ 且 $n=C_c t_f w$ 在类 $c$ 的格坐标中为整矩阵。这里 $C_c=\mathrm{classCoord}(c)$。取此 $n$。类坐标变换保持 Gram 配对，并把两套框架送到相对位置 $K$ 的两套标准框架。因此 $n$ 与相应的各向同性框架正交。又 $L$ 对链接的作用就是与 $z,\gamma z$ 配对，所以 $n$ 在整模型里与 $z,Kz$ 的配对等于 $L_fM$。若 $M$ 的第一组中间坐标为 $(p,0)$，则类坐标变换的 $X_0$ 块给出 $n$ 的中间坐标 $C_{c,X_0}p$。 [数学证明 · 类坐标保持配对](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l102-fillingclasscoord_gram) · [数学证明 · 末两列的配对等于 $L$ 值](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l72-fillingframepair_last_eq_zformpair_mul) · [Lean 源码 · 直接取类格中的整提升矩阵](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=138#L130)

### L151 Filling.HasIntegralLifts.exists_orthogonal_split

设 $m^*Qy=0$，且 $(m\mid y)_f f$ 有整提升，其中 $f$ 是有限位可逆矩阵。对 $f^{-1}$ 应用三角本原化，取

$$
B=\begin{pmatrix}a&z_0\\0&v\end{pmatrix}
\quad\text{使}\quad f^{-1}B\in\mathrm{GL}(\widehat{\mathcal O}).
$$

已有整提升可以右乘这个整可逆矩阵，故 $m_f a$ 与 $m_f z_0+y_f v$ 均有整提升。由于 $m$ 与 $y$ 在 $Q$ 下正交，$\det((m\mid y)^*Q(m\mid y))=\det(m^*Qm)\det(y^*Qy)$。又 $[\det f]=[\det B]=[\det a][\det v]$，因为整可逆换基的指数为 $1$。这两式给出 $\Delta(m,a)\Delta(y,v)=\Delta((m\mid y),f)$。 [Lean 源码 · 用保持先前列空间的换基拆开两个平方判别式](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=162#L146)

## 末坐标及链接交叉项

### L167 Filling.HasLevel.exists_mem_link_termDisc_eq

要在 $\Lambda_\gamma$ 中取得一列 $(a-z,u z)$，并使

$$
\mathfrak g(\gamma)=D_j\overline{D_j}(1-u\bar u),
$$

这里 $D_j$ 是未归一化的主子式。最高层时，取 $x=(N/\det Z)\operatorname{adj}(Z)\mathbf e_o$，于是 $Zx=N\mathbf e_o$，$x_o=ND_o/D_n$。向量 $\gamma Fx$ 与两个各向同性框架都正交。其两个中间部分分别是 $a-z$ 和 $x_o z$，所以取 $u=x_o$。代入 $\mathfrak g=|D_n|^2-N^2|D_o|^2$ 即得等式。低层时，由逆元的正常形取共有向量 $Fw=\gamma Fx$ 且 $w_o=-1$。此时 $a=0$、$u=x_o$，酉性给出 $u\bar u=1$，而低层 $\mathfrak g=0$，等式同样成立。 [数学证明 · 用框架配对读出中间坐标](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l215-fillingnorm_sq_middle_part_eq) · [Lean 源码 · 用伴随矩阵或共有向量构造两端的末坐标](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=179#L165)

### L181 Filling.one_le_xRowsIndex_and_saturationIndex

取 $\Lambda_\gamma$ 的任一有理基，对它应用整提升判别式界。所得 $I(K)I(K^{-1})J_s(K)\ne0$。因为三个指数都是自然数，每个至少为 $1$。类大小量的分母为 $I(K)I(K^{-1})>0$，分子至少为 $N^f D>0$，所以类大小量严格为正。 [Lean 源码 · 由指数乘积非零逐项推出正性](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=184#L181)

### L193 Filling.minorNorm_sq_le_linkDiscSq_mul

设 $\gamma$ 是相容约化类的一个项，且固定向量的素数范数积至少为 $x$。令 $y$ 的 $r$ 列在链接 $\Lambda_\gamma$ 中，且 $Ly$ 满列秩。假设 $w$ 有整提升，并满足 $L_fw=(Ly)_f v$，其中 $v$ 有限位可逆。设 $\Omega_\gamma=\prod_v|\Phi_v(\mathfrak g(\gamma))|$，$B_\gamma=\max(\Omega_\gamma,N^f D)$。还假设当 $i=0$ 时有 $\dim(\Lambda_\gamma\cap\ker L)+r=\dim\Lambda_\gamma$。要证 $r\le1+(j-o)_+$，并对 $x'=x$（当 $j=n$ 且 $i=0$）或 $x'=1$（其余情形）得到

$$
(x' D)^2\le \Delta(y,v)B_\gamma^2.
$$

对 $\gamma$ 和 $\gamma^{-1}$ 分别使用末坐标构造，再把逆元链接的两端换回，得到两列 $\epsilon=((a-z,u z),(u' z,a'-z))$，均在 $\Lambda_\gamma$ 中。两列关于 $H$ 的配对为零，故 $u'=\bar u$。对链接中的任何列矩阵 $y_0$，两端的 $T$ 配对相等。代入 $Q$ 后，两列 $\epsilon$ 的配对恰读出 $L$ 值，即

$$
\epsilon^*Qy_0=Ly_0,\qquad
L\epsilon=N\begin{pmatrix}1&-\bar u\\-u&1\end{pmatrix}.
$$

低层有 $u\bar u=1$，故 $L\epsilon$ 的秩为 $1$。因为 $Q$ 正定，$\epsilon$ 的秩等于 $\epsilon^*Q\epsilon=L\epsilon$ 的秩。所以 $Ly=\epsilon^*Qy$ 的秩至多为 $1$。最高层时 $\mathfrak g\ne0$，$L\epsilon$ 可逆，故 $L$ 在链接上的秩为 $2$。当最高层且 $i=0$，维数假设和秩–零化度公式给出 $r=2$。 [Lean 源码 · 构造测试列并算出末坐标配对矩阵](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=215#L193) · [Lean 源码 · 用非零子式和列数检查末坐标的秩](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=229#L216)

在 $Ly$ 选一个非零的 $r$ 行子式，对应选 $\epsilon$ 的列 $\epsilon_J$。则 $(\epsilon_J)^*Qy$ 可逆，有限位加上 $v$ 后的同一子式仍有非零行列式。由整提升，这个阿代尔矩阵是整的，故行列式指数至少为 $1$。若 $j=n$ 且 $i=0$，它正是整提升与 $z,Kz$ 的两行配对，提升与各向同性框架正交。约化相容且固定向量的素数范数积至少 $x$，所以对应的行列式指数至少为 $x$。对 $\epsilon_J,y$ 用 Gram 行列式不等式，得到

$$
(x')^2\le |\operatorname{Nm}(\det(\epsilon_J^*Q\epsilon_J))|\,\Delta(y,v).
$$

当 $r=0$ 或 $1$，右边第一个因子分别为 $1$ 或 $N^{2f}$，均至多 $(B_\gamma/D)^2$。当 $r=2$，它是 $\det(L\epsilon)=N^2(1-u\bar u)$ 的绝对域范数。由于 $D=|\operatorname{Nm}(D_n)|/N^{2f}$，取各无穷位绝对值的乘积再平方，得到 $(\Omega_\gamma/D)^2$。这也至多 $(B_\gamma/D)^2$，于是得到判别式界。 [数学证明 · 固定向量素数给配对行列式的指数下界](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l158-fillingle_genindex_det_of_fixesnormatleast) · [数学证明 · Gram 行列式不等式](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l45-fillingliouville_gram) · [Lean 源码 · 用非零子式并逐秩计算测试列的判别式](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=232#L216)

[Lean 源码](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=232#L193)

### L239 Filling.exists_link_split_le_classGauge

令 $A=\Lambda_\gamma\cap\Lambda_{\gamma'}$，$A_0=A\cap\ker L$，$V$ 为 $A_0$ 在第一份 $X_0$ 中的投影。若两端的 $z$ 坐标都为零，链接的 $H$ 自正交性使两端的 $X_0$ 范数相等。因此投影 $A_0\to V$ 单射。取 $A_0$ 的基 $m_0$，记其第一份 $X_0$ 坐标为 $p$，则 $m_0^*Qm_0=p^*p$。在正定度量 $Q$ 下按正交补把 $m_0$ 延长为 $A$ 的基 $m=(m_0,u)$，再用 $y$ 延长为 $\Lambda_\gamma$ 的基 $(m,y)$。令 $i$ 为 $y$ 的列数，故 $i=k+1-\dim A$，且 $i=0$ 时 $A=\Lambda_\gamma$。$Lu$ 有左逆，因为 $A$ 中 $L$ 的核正是 $A_0$。上一条控制 $r=\#\mathrm{cols}(u)$，由 $k+1=\dim V+r+i$ 得

$$
k\le\dim V+i+(j-o)_+ .
$$

[数学证明 · 从非退化子空间延长到正交补基](/proof/notes?file=src%2FNew%2FFilling%2FGramLiouville.lean#l33-fillingexists_basis_extend_ker) · [Lean 源码 · 按末坐标的核与交链接依次延长基](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=269#L239)

用整提升引理给 $(m,y)_f e$ 选换基，得 $\Delta((m,y),e)(I(K)I(K^{-1})J_s(K))^2\le D^2$。先按 $m$ 和 $y$ 拆分，再把 $m$ 按 $m_0$ 和 $u$ 拆分。得到 $m_f z+y_f v$ 有整提升，且总判别式分解为 $\Delta(m_0,a)\Delta(u,a_u)\Delta(y,v)$。当 $i=0$，$u$ 的列数补足了 $\Lambda_\gamma\cap\ker L$ 到整个 $\Lambda_\gamma$，故上一条在该情形适用。它给出 $\Delta(u,a_u)\ge (x'D/B_\gamma)^2$。 [Lean 源码 · 两次三角拆分以及对第二组应用末坐标下界](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=269#L254)

第一组 $m_0$ 的提升在格坐标中整，其 $X_0$ 部分是 $C_{c,X_0}p_f a$。由框架正交性和两端 $z$ 坐标为零，与 $KF$ 的框架值等于某个整 $X$ 系数乘 $Z(K)$ 的共轭前 $o$ 行，故落入这些行生成的整列格。子格判别式和相对指数引理给出 $d>0$、$I_\gamma\ge1$ 以及

$$
(d I_\gamma)^2\le\Delta(m_0,a),
$$

其中 $d=\mathrm{latticeDisc}(c,V)$，$I_\gamma=\mathrm{frameValueIndex}(c,K,1,V)$。把两组下界代入总判别式并消去 $D^2$，得到

$$
\bigl(d I_\gamma J_s(K)\,x'\bigr)^2\Delta(y,v)
\le \left(\frac{B_\gamma}{I(K)I(K^{-1})}\right)^2 .
$$

左边括号是配对不变量 $P_\gamma$ 乘 $x'$，右端是类大小量 $G_\gamma$ 的平方。 [数学证明 · 格的判别式乘相对指数的上界](/proof/notes?file=src%2FNew%2FFilling%2FGramLiouville.lean#l64-fillingsublatticedisc_mul_index_sq_le) · [Lean 源码 · 比较第一组的格判别式并代入总界](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=278#L270)

[Lean 源码](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=278#L239)

### L284 Filling.pairInvariant_mul_le

设 $\gamma,\gamma'$ 同层 $j$ 且同属约化类 $(c,s,c')$，其中 $s$ 相容并满足固定向量的范数积条件。交换两项各用一次上一条，得到交链接 $A$ 在两边的补基 $y,y'$，它们各有 $i=k+1-\dim A$ 列。若 $i=0$，两链接相等。若 $y^*Hy' t=0$，则 $y't$ 对 $y$ 的各列正交，也对 $A$ 正交，因为 $A$ 包含于 $\Lambda_{\gamma'}$。于是它对全部 $\Lambda_\gamma$ 正交。链接的自正交性表明 $y't\in\Lambda_\gamma$，而它本就在 $\Lambda_{\gamma'}$，所以在 $A$ 中。补基条件给出 $t=0$，即 $y^*Hy'$ 可逆。 [数学证明 · 链接等于自身的正交补](/proof/notes?file=src%2FNew%2FFilling%2FStableCells.lean#l71-mem_link_iff_orthogonal) · [Lean 源码 · 对两边取相同余维，对补基检查配对非退化](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=304#L284)

整提升给出经过有限位换基的列 $m_f z+y_f v$ 及 $m_f' z'+y'_f v'$，其中 $m,m'$ 都在 $A$ 内。由于 $H$ 在单个链接上恒为零，这两组列的交叉配对恰等于 $v^*(y^*Hy')_f v'$。按链接配对公式，交叉配对来自其提升与 $J(1-\gamma(\gamma')^{-1})$ 的配对。在类格坐标中相对位置 $K,K'$ 同余，所以 $1-K(K')^{-1}$ 的各项可被层 $g$ 整除。故除以 $g$ 后的交叉配对仍整。其行列式为伊代尔，广义指数至少为 $1$。 [数学证明 · 用两边的提升计算交叉配对](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l125-fillinggram_linkmatrix_mul) · [Lean 源码 · 同一约化类使交叉配对可被 $g$ 整除](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=313#L305)

令 $R=Q^{-1}H$。比较各对角元可得 $QR=H$、$R^*QR=4Q$。对 $g^{-1}y$ 和 $Ry'$ 应用 Gram 行列式不等式。两边自 Gram 的缩放分别为 $g^{-2}$ 和 $4$，对 $i$ 阶行列式取域范数后给出

$$
1\le (2/g)^{4if}\Delta(y,v)\Delta(y',v').
$$

将两边各自的补格判别式上界相乘，再用此下界消去 $\Delta(y,v)\Delta(y',v')$。取非负平方根得到

$$
P_\gamma P_{\gamma'}(x')^2\le (2/g)^{2if}G_\gamma G_{\gamma'} .
$$

其中 $x'=x$ 当 $j=n$ 且 $i=0$，其余情形为 $1$。维数界 $k\le\dim V+i+(j-o)_+$ 已由补基构造给出。 [Lean 源码 · Gram 不等式提取每个补方向的层因子，并合并两边上界](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=315#L292)

[Lean 源码](/?file=src%2FNew%2FFilling%2FLinkPairing.lean&view=source&end=315#L284)
