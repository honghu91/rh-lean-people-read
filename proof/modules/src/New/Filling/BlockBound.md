# 链接块中近项的加权计数与振幅

记 $o=\varrho$、$n=o+1$、$k=\dim X_0$、$f$ 为无穷位数，$\tau=b^{kf/4}$。把固定左类 $c$ 的项写成 $p=(c',\gamma)$，相对位置为 $K_p=h_c^{-1}\gamma_f h_{c'}$。一个保留代表是框架固定双陪集中选出的代表，且在无穷位近。下文先估计格判别式与相对指数给出的权重，再控制同一链接块的振幅。 [数学证明 · 近项、层和权重的定义](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l371-fillingisnearrep)

顶层振幅所用的开胞腔估计来自截面、紧积分域与完整 Bessel 核的均方界。 [数学证明 · 开胞腔的局部 Bessel 核估计](/proof/notes?file=src%2FNew%2FRealPlace%2FOpenCellBound.lean)

列类上的平均使用按稳定子加权的类积分及其换层公式。 [数学证明 · 类积分与右平移](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l165-classintegral_sum)

## 判别式与整框架的计数

### L21 Filling.sum_latticeDisc_inv_le

给定非负整数 $s$。对每个列类 $c$，令 $F(c)$ 为所有余维 $s$ 的 $T\subset X_0$ 的 $\mathrm{latticeDisc}(c,T)^{-(k+1)}$ 之和。记 $K_{\rm lat}$ 为标准紧开群 $K_f$ 中保持全空间格的子群，$\mathcal A=K_f/K_{\rm lat}$。先固定任一有限酉元 $u$，估计 $\sum_{\phi\in\mathcal A}F([u\phi])$。将 $u\phi$ 化到该列类选定的代表时，左乘一个有理酉元，右乘列层的元素。后者属于 $K_{\rm lat}$，所以可把 $\phi$ 的代表调整为仍在同一陪集的整酉矩阵 $y_\phi$。移动子空间时同时施加相应有理酉变换，余维与 Gram 配对均保持。 [Lean 源码 · 选择相容的类代表和陪集代表](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=34#L21)

对移动后的固定 $T$，记 $d_u(T)$ 为 $T$ 与标准格 $u\widehat{\mathcal O}^k$ 相交的判别式。记 $r_\phi$ 为 $y_\phi^{-1}$ 在指定坐标的行，$i_\phi(T)$ 为该行在这个子格取值所得的格模 $\bar\pi\widehat{\mathcal O}$ 的相对指数，其中 $\bar\pi$ 是数据中的有限伊代尔。按中间格的换基公式，列类的格要求这一指定行的值被 $\bar\pi$ 整除。对子空间的格基使用判别式乘指数界，得移动前的判别式至少为 $d_u(T)i_\phi(T)$。 [数学证明 · 指定行的整除条件](/proof/notes?file=src%2FNew%2FFilling%2FLatticeChart.lean#l34-isintmatrix_middlebasechange_mul) · [数学证明 · 格判别式乘相对指数](/proof/notes?file=src%2FNew%2FFilling%2FGramLiouville.lean#l64-fillingsublatticedisc_mul_index_sq_le) · [Lean 源码 · 将类格的判别式换到 $u$ 的格上](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=64#L53)

对 $r_\phi$ 应用同余加权计数，输出维数为一，输入子格的余维为 $s$，幂指数为 $k+1$。若两个 $r_\phi$ 模 $\bar\pi$ 同余，右乘其中一个 $y_\phi$，可见两个代表的商在指定行模 $\bar\pi$ 等于单位矩阵。按稳定子的刻画，它们代表同一陪集。所以同余组至多一个元素。又 $[\bar\pi]=N^f$，因为 $\bar\pi\pi=N$ 且共轭保持广义指数。故 $\sum_\phi i_\phi(T)^{-(k+1)}\le N^{f(s+1)}$。乘以 $d_u(T)^{-(k+1)}$ 后对 $T$ 求和，使用标准格的倒判别式和上界，得

$$
\sum_{\phi\in\mathcal A} F([u\phi])
\le N^{f(s+1)}(200fk\,\mathrm{rd}_E)^{fs(k+1)}.
$$

[数学证明 · 指定行同余刻画格稳定子](/proof/notes?file=src%2FNew%2FFilling%2FLatticeChart.lean#l57-inclhfin_mem_latstabilizer) · [数学证明 · 同余类中的加权计数](/proof/notes?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean#l20-fillingtsum_inv_index_pow_le_of_congr) · [数学证明 · 一个标准格上的倒判别式和](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l65-fillingtsum_sublatticedisc_inv_le) · [Lean 源码 · 交换子空间和陪集求和并代入指数](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=52#L34)

由可容许性，$|\mathcal A|\ge(N^k/b)^f$。除以陪集数后，用 $N\le b^{60n}$、$(200fk\,\mathrm{rd}_E)^{1000}\le b$，得到平均至多

$$
N^{-kf}b^{f[1+60n(s+1)+s(k+1)/1000]}
\le N^{-kf}\tau^{s+1}.
$$

最后一式由 $k\ge2000n$。这个估计对每个 $u$ 成立。用类积分对 $u$ 求和，右平移不改变类积分，因此对 $\phi$ 取平均与原类积分相等。列层的类稳定子平凡，所以在这个层上的类积分适当地归一后是普通有限类和。于是 $\sum_cF(c)\le \#\{c\}N^{-kf}\tau^{s+1}$。 [引用引理 · 类积分的右平移公式](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l165-classintegral_sum) · [数学证明 · 列层的类和是普通有限和](/proof/notes?file=src%2FNew%2FFilling%2FLatticeChart.lean#l74-classsum_eq_sum) · [Lean 源码 · 以类积分把陪集平均传到全体列类](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=75#L65)

[Lean 源码](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=75#L21)

### L93 Filling.HasLevel.norm_shared_vector_lt

设 $\gamma$ 近且有层 $j$，$Y=P_j(Z(\gamma))$，$b_0\ge j$ 是一个框架指标。共有向量引理给出 $Fw=\gamma FY^{-1}\mathbf e_{b_0}$。若 $u\in\mathcal U^0$，它固定 $Fw$，所以 $(u\gamma)F\operatorname{adj}(Y)\mathbf e_{b_0}=(\det Y)Fw$。要估计的是右端的第 $a$ 个各向同性坐标。 [数学证明 · 补齐矩阵的逆列给共有向量](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l413-fillinghaslevelexists_shared_frame_vector) · [Lean 源码 · 用共有向量消去左侧的幺幂元](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=98#L93)

在一个无穷位，取 $y$ 和 $\gamma_\infty^{-1}y$ 都在框架盒中。再取 $\omega$ 属于 Bessel 幺幂群，使 $A=\omega y$ 的算子范数至多 $b^{6n+2}$。记框架尺度为 $d_a$。对这两个盒内点 $z$，把 $A z^{-1}F$ 取框架行，并用 $d_{\rm row}/d_{\rm col}$ 缩放元素，分别得矩阵 $G_1,G_2$。因为 $Ay^{-1}=\omega$ 在框架上为单位上三角，$\det G_1=1$。对共有向量等式施加同样线性变换，等式成为 $G_1\Phi_v(w)=G_2\Phi_v(Y^{-1}\mathbf e_{b_0})$。故向量 $(\Phi_v(w),\Phi_v(Y^{-1}\mathbf e_{b_0}))$ 解方程

$$
\begin{pmatrix}G_1&-G_2\\0&\Phi_v(Y)\end{pmatrix}
\binom{\Phi_v(w)}{\Phi_v(Y^{-1}\mathbf e_{b_0})}
=\binom{0}{\mathbf e_{b_0}}.
$$

由 Cramer 法则，$\Phi_v((\det Y)w_a)$ 等于这个 $2n$ 阶矩阵将该列换成右端后的行列式。 [Lean 源码 · 写出两个近框架的线性方程并替换一列](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=118#L98)

两个盒的框架范数至多 $b^{2n^2}$，尺度比至多 $b^{23o}$。连同 $A$ 的范数，得到 $G_1,G_2$ 各项绝对值至多 $b^{5n^2}$。同一界也控制 $\Phi_v(Y)$ 及替换列。故矩阵算子范数至多 $(2n)^2 b^{5n^2}\le b^{5n^2+4}$，行列式模至多 $b^{10n^3+8n}$。由 $o\ge10^5$、$2\le b$ 与 $q_0\ge b^{10}$，其两倍严格小于 $q_0^{n^4}$，即得所求界。 [Lean 源码 · 用逐项界估计行列式并换成 $q_0$ 的幂](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=125#L119)

[Lean 源码](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=125#L93)

### L130 Filling.tsum_invPowWeight_le_of_codim_le

固定左类 $c$、层 $j$ 和标签 $t$。设 $A$ 是这类保留近项的集合，$T\subset X_0$ 的余维 $l$ 至多为 $s$，且 $\mathrm{frameValueIndex}(c,K_p,g,T)\mid n(K_p)$ 对所有 $p\in A$ 成立。要估计 $\sum_{p\in A}n(K_p)^{-k}$。按有理框架矩阵 $Z$ 先分组。$Z$ 的 $n^2$ 项都是代数整数，各无穷位绝对值至多 $b^{5n^2}$，故不同矩阵至多 $(1+2b^{5n^2})^{2n^2f}$ 个。 [数学证明 · 有界整矩阵的分离点计数](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l287-fillingencard_integral_le) · [Lean 源码 · 先按有理框架矩阵分组](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=143#L127)

固定一个 $Z$，令 $Y=P_j(Z)$、$M=q_0^{n^4}$、$d=Mg\det(YY^*)$。$d$ 是非零代数整数。对相对位置的中间框架矩阵的共轭转置使用同余加权计数。输入是 $T$ 的本原整列基，配对使其落在 $k+1$ 维中间空间，输出列有 $n$ 项，因此输入剩余维数为 $l+1$。同余所用的模取 $g$ 倍的完整行格加上 $(g^{-1}Y^{-1})_f^*$ 的整格原像。它包含 $d\widehat{\mathcal O}^{\,n}$，因为乘伴随矩阵后剩余系数为 $M\det Y$ 或其共轭，仍整。它也包含定义框架值指数用的 $g$ 倍完整行格，所以同余计数所需的相对指数整除 $n(K_p)$。因此只需估计其中同余纤维的大小，所得权和至多再乘 $[d]^{n(n+l+1)}$。 [数学证明 · 模同余的加权计数](/proof/notes?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean#l20-fillingtsum_inv_index_pow_le_of_congr) · [Lean 源码 · 构造 $d$ 并核对输入格和相对指数](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=162#L144) · [Lean 源码 · 模包含 $d$ 倍整格](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=215#L213)

在一个同余纤维中，固定参考项。中间框架平移引理使每个项的下部行与参考项仅差 $g\ell$ 乘完整各向同性行，且 $\ell$ 的列在类格中整。对每项取左侧框架固定的整 Eichler 变换，消去这一差。因此可以把这些项的框架在首 $o$ 行以下全部对齐。再按有限类坐标中的首 $o$ 行模 $d$ 分组，组数至多 $[d]^{on}$。 [数学证明 · 同余中间行给出整格平移](/proof/notes?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean#l87-fillinghaslevelexists_frameimage_torows₂_eq_add) · [数学证明 · 构造整的 Eichler 变换](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l227-fillingexists_mem_classunip) · [Lean 源码 · 对齐下部框架并按剩余行取同余类](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=179#L164)

现在比较同一小组的两项。对齐后的首行差可写为 $\xi=dX$，其中 $X$ 是有理整矩阵。设 $P$ 为 $Z$ 的前 $o$ 行。两个框架像的自 Gram 相同，且只有首部行有差，故 $\xi^*P+P^*\xi=0$，也即 $X^*P+P^*X=0$，因为 $d$ 在共轭下固定。对每个 $b_0\ge j$，上一条的短向量界说明 $\xi\operatorname{adj}(Y)\mathbf e_{b_0}$ 在每个无穷位的各项绝对值小于 $M$。而它等于 $M$ 乘整列 $g\det(YY^*)X\operatorname{adj}(Y)\mathbf e_{b_0}$。用整元的小范数判据，推出 $X\operatorname{adj}(Y)\mathbf e_{b_0}=0$。 [Lean 源码 · 由 Gram 等式得反 Hermitian 关系，并消去伴随矩阵的高位列](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=196#L180)

令 $\alpha$ 为 $\operatorname{adj}(Y)$ 的前 $o$ 列，$U=X\alpha$，$D=\det Y$，并置

$$
\sigma=M\bigl(\bar D U-DU^*-(P\alpha)^*U\bigr).
$$

由 $X^*P=-P^*X$，$U^*P=-(P\alpha)^*X$，且 $(P\alpha)^*U$ 反 Hermitian，因此 $\sigma$ 为整反 Hermitian 矩阵。若 $j=n$，则 $P\alpha=DI_o$，第一与第三项相消，得到 $\sigma P=M D\bar D X$。若 $j\le o$，前一步的消失使 $UP=X\operatorname{adj}(Y)Y=DX$，这时第二与第三项相消，同样得到 $\sigma P=M D\bar D X$。于是 $g\sigma P=\xi$。用中心的整幺幂变换把它加到首部行，两个调整后的框架完全一致。因为标签相同，框架唯一性给出两项相等。故每个小组至多一个元素。 [数学证明 · 相同框架和标签唯一确定保留项](/proof/notes?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean#l70-fillingislabelledtermeq_of_frameimage_eq) · [Lean 源码 · 构造 $\sigma$，分两种层验证恰好补上首行差](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=210#L197)

由 $|\Phi_v(D)|^2\le b^{11n^3}$、$g\le b^{23}$ 和 $q_0\le b^{11}$，有 $[d]\le b^{100 n^4 f}$。同余计数与小组计数使它的总指数为 $n(n+l+1)+on=n(2n+l)\le2n^2(l+1)$。再乘不同 $Z$ 的个数，用 $l\le s$，得到

$$
\sum_{p\in A}n(K_p)^{-k}\le b^{2000 n^6(s+1)f}.
$$

[数学证明 · 近项的主子式界](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l302-fillingisnearnorm_map_leadingminor_le) · [Lean 源码 · 代入 $d$ 的广义指数与两层计数](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=154#L147) · [Lean 源码 · 合并最终指数](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=212#L211)

[Lean 源码](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=215#L130)

### L222 Filling.submoduleIndex_gIdele_smul

设整模 $N_0\subseteq M_0$ 且 $[M_0:N_0]\ge1$。因 $g$ 整，有 $gN_0\subseteq gM_0\subseteq M_0$ 及 $gN_0\subseteq N_0\subseteq M_0$。标量 $g$ 在阿代尔中可逆，故 $[gM_0:gN_0]=[M_0:N_0]$。沿两条链计算 $[M_0:gN_0]$，并消去非零因子 $[M_0:N_0]$，得到 $[M_0:gM_0]=[N_0:gN_0]$。 [Lean 源码 · 比较两条指数链](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=226#L221)

## 配对权的总和

### L232 Filling.sum_pairWeight_le

固定层 $j$，令 $m=\min(j,o)$。将非零配对权按左类 $c$、共同约化的 Bessel 标签 $t$ 和共同链接投影 $T\subset X_0$ 分组，并记 $i=\operatorname{codim}T$。每组还可先固定第一项 $\gamma$，再遍历同约化的第二项 $\gamma'$. 权的公共因子是 $M_i^{-1}\mathrm{latticeDisc}(c,T)^{-(k+1)}$。两项依次贡献倒 $k$ 次幂，分别使用以下两个指数

$$
n_1=[\widehat{\mathcal O}^{\,m}:g\widehat{\mathcal O}^{\,m}]\,
\mathrm{frameValueIndex}(c,K_\gamma,1,T),
\qquad n_2=\mathrm{saturationIndex}(K_{\gamma'}).
$$

[数学证明 · 配对权的各项因子](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l380-fillingtermweight) · [Lean 源码 · 按余维、标签和共同链接重编非负和](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=242#L230)

对第一项，设 $A$ 为完整各向同性行格，$A_j$ 为前 $m$ 行格，$V_T$ 为 $T$ 的格给出的框架值格。因为 $g A\subseteq A$，

$$
[V_T:V_T\cap gA]=[V_T:V_T\cap A]\,[V_T\cap A:V_T\cap gA].
$$

第二因子整除 $[A:gA]$。前导行格在全行格中的指数有限且非零，所以前面的缩放指数等式给出 $[A:gA]=[A_j:gA_j]$。因 $A_j$ 由 $m$ 列生成，$[A_j:gA_j]$ 又整除 $[\widehat{\mathcal O}^{\,m}:g\widehat{\mathcal O}^{\,m}]$。所以 $g$ 处的框架值指数整除 $n_1$，第一项可直接用余维 $i$ 的倒幂和界。 [数学证明 · 行格指数和饱和指数非零](/proof/notes?file=src%2FNew%2FFilling%2FLinkPairing.lean#l181-fillingone_le_xrowsindex_and_saturationindex) · [Lean 源码 · 将三个相对指数相乘或比较整除](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=250#L245)

固定第一项 $\gamma$。令 $T_0\subseteq T$ 为与 $\gamma F$ 各列正交的 $X_0$ 子空间，故 $\operatorname{codim}T_0\le i+n$。对 $t_0\in T_0$，把它视为全空间中只带 $X_0$ 坐标的向量。$\gamma^{-1}t_0$ 与 $F$ 正交，故它的中间分量 $t_1$ 在 $X_0$ 中。于是 $(t_0,t_1)\in\Lambda_\gamma$。由于 $T$ 来自共同链接，另有 $(t_0,t_1')\in\Lambda_\gamma\cap\Lambda_{\gamma'}$，且 $t_1'\in X_0$。两者的差 $(0,t_1-t_1')$ 在 $\Lambda_\gamma$ 中，其自配对为零。$X_0$ 正定，所以 $t_1'=t_1$。对 $\Lambda_{\gamma'}$ 中的这个配对，选提升 $t_0+x$，其中 $x\in X$，使 $(\gamma')^{-1}(t_0+x)$ 与 $\gamma^{-1}t_0$ 只差一个 $X$ 向量。因此

$$
(\gamma'\gamma^{-1}-1)t_0\in X+\gamma'X.
$$

[Lean 源码 · 以共同链接与正定性识别其第二坐标，得到有理提升关系](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=281#L251)

在类格坐标中，令 $K,K'$ 为两项对共同约化类的相对位置。$K'K^{-1}-1$ 被 $g$ 整除。因此对类格中来自 $T_0$ 的每列 $p_0$，向量 $-g^{-1}(K'K^{-1}-1)p_0$ 整，并由上式在 $(X+K'X)$ 的饱和格中。用线性映射 $g(K'F)^*J_{\rm lat}$ 作用到它，所得为 $(K'F)^*J_{\rm lat}p_0$，因为另一项等于 $(KF)^*J_{\rm lat}p_0=0$。同一映射将生成 $X+K'X$ 的整框架列送进 $g$ 倍的各向同性行格。故饱和格与框架列格的商映出的部分包含 $T_0$ 的框架值相对商。因此 $\mathrm{frameValueIndex}(c,K',g,T_0)\mid n_2$，第二项可用余维 $i+n$ 的倒幂和界。 [数学证明 · 用格映射比较相对指数的整除](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean#l31-fillingsubmoduleindex_dvd_of_le) · [Lean 源码 · 从两项的层同余构造饱和格中的整列](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=292#L256)

两次倒幂和合起来至多 $b^{2000n^6(2i+n+2)f}\le\tau^{i+1}$，这里 $2000n^6(2i+n+2)\le10^5n^9(i+1)$。对 $T$ 及 $c$ 的倒判别式求和，上界为 $\#\{c\}N^{-kf}\tau^{i+1}$。再乘标签数 $|\overline{\mathcal S}|$，并除以 $M_i=|\overline{\mathcal S}|\#\{c\}N^{-kf}(2\tau^2)^i$，固定余维 $i$ 的权和至多 $2^{-i}\tau^2$。最后对 $i\ge0$ 求和，总量至多 $2\tau^2$。 [Lean 源码 · 合并两个倒幂和及判别式和，得到收敛的几何级数](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=297#L293)

[Lean 源码](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=297#L232)

## 链接块的振幅

### L304 Filling.enorm_amplitudeSum_le_classSize_top

设稳定项集 $T$ 中的每项满足 $\mathfrak g(\gamma)\ne0$，于是都在最高层，且 $Z(\gamma)$ 可逆。固定 $(c,s,c')$。先看混合双陪集 $\mathcal U_c(g)\gamma\mathcal U_{c'}^0(g)$。若 $u\gamma=\gamma v$，其中 $v$ 固定 $F$，则 $u$ 固定 $\gamma F$。取 $\gamma FZ(\gamma)^{-1}$ 的前 $o$ 列，它们在对偶各向同性坐标上的矩阵为单位阵。幺幂元 $u$ 固定这样的列只能为一，所以 $v$ 也是一。故混合双陪集的两侧作用是自由的。 [引用引理 · 固定对偶坐标满秩的列的幺幂元为一](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean#l174-eq_one_of_mem_besselu_of_fix) · [Lean 源码 · 由满框架 Gram 块可逆推出混合双陪集的自由性](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=327#L307)

每个混合双陪集中选一项 $\rho$，有保留近项时优先取这种项。把原振幅权换成仅在所选代表 $\delta=\rho$ 非零的权 $\omega_{c'}(\delta_\infty^{-1}y)$。固定右侧 $\mathcal U_{c'}^0(g)$ 的一个左陪集，恰有一个左、右移动对将 $\delta$ 送到 $\rho$，这由自由性与代表所在的双陪集给出。于是盒分割函数 $\omega_{c'}$ 的轨道和为一，满足振幅换权引理。若某代表的截断振幅被积函数非零，则两个端点都在截断区域，且右端由 $\omega_{c'}$ 的支撑条件已在盒中。将左端用 $\mathcal U_c(g)$ 移入盒，右端保持，得到同一混合双陪集中的近项。再取它的框架固定双陪集代表，近性仍保持。因此原先选出的 $\rho$ 必是保留近项。 [数学证明 · 轨道和为一可替换振幅权](/proof/notes?file=src%2FNew%2FFilling%2FAmplitudeSums.lean#l119-hassum_amplitudesum_change_of_weight) · [Lean 源码 · 以盒分割归一并排除无近项的代表](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=363#L355)

对留下的近项 $\gamma$，取 $x=\prod_v|\Phi_v(\mathfrak g(\gamma))|$、$a=\mathrm{classSize}(n,x)$。框架矩阵整且 $\mathfrak g\ne0$，所以 $x\ge1$。已有顶层质量比较给出 $a\ge b^{-k^3f}$，以及各无穷位开胞腔质量的乘积至多 $(\nu a/2)^2$。开胞腔引理在每个无穷位给出紧域 $A_v$ 和概率分布下的平移 $t_v$，其平移完整核满足 $L^2$ 收缩界。取各位概率的乘积，测试函数为 $\omega_{c'}$，其值介于零和一。因为 $t_v$ 在框架固定群与 $\mathcal H$ 生成的群内，$\omega_{c'}$ 的值在这些平移下保持。各位收缩界的乘积控制了紧域上完整加权振幅的平均平方范数。故可选一组同时满足支撑条件的平移，使完整振幅在 $\prod_v A_v$ 上的范数至多 $\nu a/2$。 [数学证明 · 顶层大小与开胞腔质量比较](/proof/notes?file=src%2FNew%2FFilling%2FSchurTest.lean#l72-fillingisnearle_classsize_and_cellmass_le) · [引用引理 · 开胞腔的完整核收缩估计](/proof/notes?file=src%2FNew%2FRealPlace%2FOpenCellBound.lean#l16-besselsystemopen_cell) · [Lean 源码 · 用概率乘积取到一组满足均方上界的平移](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=354#L331)

为比较截断振幅，在所选平移下换元 $y_v\mapsto\gamma_v t_v y_v$。截断核非零且 $\omega_{c'}\ne0$ 时，右端的框架在盒内，移去 $t_v$ 后仍在盒内。左端的 Bessel 大小至多 $b^{6n+2}\le b^{2n^2}$，满足开胞腔引理的支撑条件，故积分点在 $A_v$ 中。因此截断振幅可限制于 $\prod_v A_v$。在该域上改用完整核，按同一换权的核差估计，误差至多 $\nu b^{-k^3f}/2\le\nu a/2$。用三角不等式，截断振幅至多 $\nu a$。最后对所选近项求和，并扩大到所有保留近项，即得结论。 [Lean 源码 · 先限制截断核的支撑，再把完整核与截断核的误差相加](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=358#L342)

[Lean 源码](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=363#L304)

### L368 Filling.enorm_amplitudeSum_le_classSize

设稳定项集 $T$ 都在层 $j$。若 $s$ 不相容，振幅和由幺幂字符抵消而为零。以下设 $s$ 相容。把 $T$ 按

$$
\prod_v|\Phi_v(\mathfrak g(\gamma))|>N^f\mathrm{minorNorm}(j,\gamma)
$$

是否成立分成两组。框架判别量及主子式范数对两侧幺幂作用不变，所以两组都稳定。第一组的判别量非零，故只能在最高层 $j=n$。这时两个前导行指数均为一，因为前导范围包含全部各向同性行。因此 $\mathrm{classGauge}$ 在此恰为左边的判别量乘积。对第一组用开胞腔的振幅估计。 [数学证明 · 约化字符不相容的振幅为零](/proof/notes?file=src%2FNew%2FFilling%2FAmplitudeSums.lean#l192-amplitudesum_eq_zero_of_not_agrees) · [Lean 源码 · 检查分组稳定性以及顶层的两个行指数](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=381#L365)

第二组对绝对振幅按框架固定双陪集重编。若某项的绝对振幅非零，Schur 不等式推出相应的盒截断有非零积分支撑，从而存在使两个端点同时在盒内的点。近性在双侧框架固定幺幂作用下保持，所以该双陪集的所选代表也是近项。对每个这种双陪集，判别量的反向不等式使薄类的绝对振幅估计适用，总振幅至多 $\nu\,\mathrm{classSize}(j,\mathrm{classGauge})$。由绝对收敛，可对这些组应用三角不等式并加上第一组，得到所述保留近项之和。取 $T$ 为一个链接中的项集，就得到单个链接块的振幅界。 [数学证明 · 薄双陪集的绝对振幅估计](/proof/notes?file=src%2FNew%2FFilling%2FThinClasses.lean#l131-fillingtsum_amplitudeabs_class_le) · [Lean 源码 · 从非零 Schur 积分取得近性，并按双陪集求和](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=394#L379)

[Lean 源码](/?file=src%2FNew%2FFilling%2FBlockBound.lean&view=source&end=394#L368)
