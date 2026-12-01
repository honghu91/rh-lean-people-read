# 用旗标、交错锥与单项式平均控制模 $p$ 维数

### L24 剩余域有限时 parahoric 的指数

parahoric 是剩余域上的抛物子群在约化映射下的逆像，因此包含约化映射的核。剩余域有限，约化目标的一般线性群有限，核的指数有限，所以包含该核的 parahoric 也有有限指数。 [Lean 源码 · 从约化映射的核传递有限指数](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=25#L24)

### L29 index_borel_le

设有限域有 $q$ 个元素。按列选择线性无关向量，得 $|\mathrm{GL}_k|=\prod_{i=0}^{k-1}(q^k-q^i)$。每个对角元有 $q-1$ 种非零取值，严格下三角元有 $q$ 种取值，这些选择给出互异的可逆下三角矩阵，故其群的阶至少为 $(q-1)^k q^{k(k-1)/2}$。用群阶相除，并提出各因子的 $q^i$，得指数至多为 $\prod_{j=1}^k\frac{q^j-1}{q-1}$。 [Lean 源码 · 将下三角坐标注入子群并除以其阶](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=38#L27)

### L43 TwistingData.excessCone

固定分块点 $a'$。考察每个字母和每对相邻坐标 $b,b+1$ 的超额线性形式。要求它在跨越分块边界 $b+1=a'$ 时至多为 $h$，在同一块内部时至多为零。满足全部条件的实数组组成这里的锥约束区域。 [Lean 源码 · 按相邻坐标是否跨块取阈值](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=44#L40)

### L49 TwistingData.finrank_excessCond_le_volume

设系数域特征为 $p$，$a'=a+1$。令 $V$ 为每个字母次数均为 $n$ 的形式中满足系数消失条件的空间。对每次 Levi 平移，凡相对于跨块根 $(a,a')$ 在某字母上的超额超过 $h$，对应系数均为零。令 $\mathcal L$ 为两块的 Levi，$\mathcal I$ 为保持完整旗标的 Iwahori，取 $\mathcal L\cap\mathcal I$ 在 $\mathcal L$ 中的陪集代表 $R$，其中含单位。要证 $\dim V$ 至多为 $|R|$ 乘放宽阈值 $h+L(k+1)$ 后的交错区域体积。 [Lean 源码 · 空间和区域的维数不等式](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=51#L46)

**将维数变成细网格上的系数计数。** 取 $m=q^t$。余类 $u$ 遍历每个坐标在 $0$ 到 $m-1$ 的整数数组。在每个字母上，若余类的指数总和为 $d_s$，就在坐标 $a$ 加上 $m(k-\lfloor d_s/m\rfloor)$。所得指数 $\gamma(u)$ 保持余类，每个字母的次数为 $km+(d_s\bmod m)$，介于 $km$ 与 $(k+1)m$。每个余类自由选取 $F_u\in V$，构造

$$
\Pi(X)=\sum_u X^{\gamma(u)}F_u(X^m).
$$

不同 $u$ 的项具有不同的指数余类，且固定余类内的指数乘 $m$ 再平移是单射，所以只要有一个 $F_u$ 非零，$\Pi$ 就非零。在特征 $p$ 下逐项取 $q^t$ 次幂，矩阵系数由整圈 Frobenius 同余保持不变，因此群的线性代入与 $X\mapsto X^m$ 交换。任一非零平移系数的指数可写成 $\alpha=m\delta+\varepsilon$，其中 $\delta$ 来自某个平移后的 $F_u$，$\varepsilon$ 来自相应平移后的 $X^{\gamma(u)}$。代入保持各字母的次数，所以 $\alpha/m$ 的每个字母总次数都在 $[n+k,n+k+1]$ 内。 [Frobenius 的循环同余](/proof/notes?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean#l108-twistingdatafrobenius_pow_congr) · [Lean 源码 · 余类补足、非零性、不动 Frobenius 及指数分解](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=102#L67)

**取最小项。** 对偶字母赋坐标权 $b$，奇字母赋 $-b$。在 $R$ 所有平移的非零项中找总权最小者 $\alpha$。跨块的那对根由 $F_u$ 的定义给出 $\delta$ 的超额至多为 $h$。每个变量的超额权至多为 $1$，补足指数 $\varepsilon/m$ 在各字母的次数至多为 $k+1$，所以 $\alpha/m$ 的跨块超额至多为 $h+L(k+1)$。对块内的一对相邻根，根变量的两权之差为 $1$。任意 Levi 平移后，可分解为某个代表的平移再作用一个 Iwahori 元。后者偶字母下为下三角、奇字母下为上三角，越过相反方向的系数在特征 $p$ 下为零，所以代入不会降低最小权。此时 $\varpi^2=p=0$，系数域中 $\varpi=0$，非零系数满足根引理在 $l=0$ 时的条件。应用它得每个块内超额至多为零。 [引用引理 · 最小项的根不等式](/proof/notes?file=src%2FNew%2FTwistedHecke%2FRootLemma.lean#l88-twistingdataroot_lemma) · [Lean 源码 · 跨块误差及块内的根引理应用](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=115#L101)

因此从 $(F_u)_u$ 到 $R$ 各平移在该区域网格上的系数取值的线性映射是单射。它的定义域维数为 $m^{kL}\dim V$，值域维数为 $|R|$ 乘区域内 $1/m$ 网格点数。除以 $m^{kL}$，令 $m=q^t$ 趋向无穷。区域由有限个线性不等式给出，且因薄层有界，其归一化网格点数趋向体积，得到所求。 [Lean 源码 · 系数映射的单射及网格极限](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=76#L52)

[Lean 源码](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=115#L49)

### L120 TwistingData.excessWeight_dotProduct_permStep

令 $\beta=L_1\nu$、$D_s=\nu_{a,s}-\nu_{a',s}$。记 $u_s,\bar u_s$ 为对应两个根变量。无论字母奇偶，$\beta_{u_s}-\beta_{\bar u_s}=D_s-P_0D_{s+1}$。在超额权的正项中，除 $s=i$ 以外，其幂指数与负项相同；$s=i$ 时正项权为 $1$，因此另加 $(1-1/q)\beta_{u_i}$。其余部分按循环移位望远镜相消，

$$
\frac1q\sum_s P_0^{[s-i]_L}(D_s-P_0D_{s+1})=-(1-1/q)D_i.
$$

相加得 $(1-1/q)(\beta_{u_i}-D_i)$。 [Lean 源码 · 用平移重排求和并留下首字母项](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=127#L117)

### L131 TwistingData.exists_mem_excessCone_mem_Icc

设 $a'=a+1$。取 $u_b=2P_0^{2(a-b)}$ 当 $b\le a$，其余取 $0$。令 $\nu_{b,s}$ 在偶字母取 $u_b$，在奇字母取 $P_0u_b$。则 $\sigma=L_1\nu$ 在偶字母为 $(P_0^2-1)u_b$，在奇字母为零。因为 $P_0\ge5$，非零坐标至多为 $P_0^{2a+3}\le P_0^{3a'}$。对任一相邻根 $(b,b+1)$，有 $u_b=P_0^2u_{b+1}+2\mathbf1_{b+1=a'}$。故上式的 $\beta_{u_i}-D_i$ 在偶字母为 $-2\mathbf1_{b+1=a'}$，在奇字母为 $-P_0(u_b-u_{b+1})$。两者均非正，在跨块处均至多为 $-2$。乘 $1-1/q\ge4/5$ 后，跨块处至多为 $-1$。因此 $\sigma$ 在阈值 $-1$ 的区域内。 [步进变换后的超额恒等式](/proof/notes?file=src%2FNew%2FTwistedHecke%2FCounting.lean#l120-twistingdataexcessweight_dotproduct_permstep) · [Lean 源码 · 构造几何级数坐标并逐字母验证](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=145#L129)

### L149 volume_sum_mem_Icc_le

设 $d\le D$。非负坐标的总和须在 $[d-1,d]$。当 $d\le0$ 时区域为空或只含原点，体积为零。否则 $D>0$。一维时区间长度至多为 $1$，即 $n=0$ 的结论。对 $n+1$ 维且 $n\ge1$，固定首坐标 $x\in[0,d]$，余下 $n$ 个坐标的总和在 $[d-x-1,d-x]$。由归纳，截面体积至多为 $(d-x)^{n-1}/(n-1)!$。积分得 $d^n/n!\le D^n/n!$，故所求体积至多为 $|D^n/n!|$。 [Lean 源码 · 按第一坐标切片并积分](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=159#L147)

### L163 HeckeSizes

设 $c=2k(k+1)dL^2+2$。这里汇集了参数的大小条件

$$
\begin{gathered}
0<2r\le k,\quad \kappa\le1\le y,\quad 2\ell=L,\quad
Lnk(\ell+2)+n+k<P_0^\ell,\\
6c+2\le y,\qquad 2(L+2)k/y\le\kappa,\\
(y+L(k+1))kP_0^{3r}+k+2\le n/y,\qquad
Ln(P_0^{-2r}+r^2/(kP_0))\le z .
\end{gathered}
$$

它们分别用于控制交错锥的平移体积、构造模 $p$ 的投影，以及限制深形式的平均代价。 [Lean 源码 · 大小条件的合取](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=166#L161)

### L173 TwistingData.index_mul_finrank_excessCond_le

由维数引理出发，取阈值 $-1$ 的非负向量 $\sigma$，将原区域整体加上 $(h+L(k+1))\sigma$。系数为正，故非负性保持。跨块超额降至零以下或等于零，块内超额仍不超过零。每个字母的薄层区间同宽平移，其上端点增加该字母的平移坐标总和。由于 Levi 与 Iwahori 都包含在分块 parahoric $\mathcal P$ 内，有 [维数与薄层体积的比较](/proof/notes?file=src%2FNew%2FTwistedHecke%2FCounting.lean#l49-twistingdatafinrank_excesscond_le_volume) · [负阈值的非负平移向量](/proof/notes?file=src%2FNew%2FTwistedHecke%2FCounting.lean#l131-twistingdataexists_mem_excesscone_mem_icc)
$[G:\mathcal P][\mathcal L:\mathcal L\cap\mathcal I]\le[G:\mathcal I]$。
约化后右侧至多为有限域旗标数的乘积界。零阈值的超额锥在 $L_1$ 下由上一节的望远镜恒等式识别为交错锥，所以旗标数的乘积因子与交错锥的体积比例抵销，只留下整个平移薄层的体积。 [引用引理 · 交错锥所占的体积比例](/proof/notes?file=src%2FNew%2FTwistedHecke%2FInterlacingCone.lean#l111-prod_mul_volume_inter_slab) · [Lean 源码 · 作平移、比较群指数并代入体积](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=203#L179)

每字母的总和上端点至多为 $n+k+1+(h+L(k+1))kP_0^{3r}\le n+n/h\le ne^{1/h}$。将薄层的体积界按字母相乘，得到 $(n^{k-1}/(k-1)!)^L e^{L(k-1)/h}$。令 $m_n=\binom{n+k-1}{k-1}$ 为每字母的单项式数，展开分子得 $m_n\ge n^{k-1}/(k-1)!$。由大小条件 $0\le L(k-1)/h\le\kappa/2\le1/2$。在此区间，指数级数满足 $e^t\le 1/(1-t)\le 1+2t$，所以 $e^{L(k-1)/h}\le1+\kappa$。因此 $[G:\mathcal P]\dim V\le(1+\kappa)m_n^L$。 [薄层体积的切片界](/proof/notes?file=src%2FNew%2FTwistedHecke%2FCounting.lean#l149-volume_sum_mem_icc_le) · [Lean 源码 · 切片体积、二项式和指数比较](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=197#L189)

[Lean 源码](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=203#L173)

### L210 TwistingData.sum_finrank_deepForms_le

由大小条件，$h\ge1$ 且下界中的 $kP_0^{3r}$ 项给出 $P_0^{3r}\le n<P_0^\ell$，故 $3r<\ell$，特别有 $2r<L=2\ell$。因此可用深形式的高代价项引理。记 $C(\beta)$ 为单项式 $\beta$ 的代价。将 $V_d$ 限制至 $C(\beta)\ge d$ 的系数给出单射，因为核中非零形式会违反该引理。对 $d<M$ 交换求和后，每个单项式至多计 $1+C(\beta)$ 次。 [引用引理 · 深形式有高代价项](/proof/notes?file=src%2FNew%2FTwistedHecke%2FDeepFormCost.lean#l21-twistingdataexists_le_weight_of_mem_deepforms) · [Lean 源码 · 取高代价坐标并交换计数次序](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=224#L205)

在全部多齐次单项式中，坐标置换保持计数，所以每字母的每个坐标平均指数为 $n/k$。每个坐标恰有 $L/2$ 个深字母，其余字母代价为零。深字母上给前 $2r$ 个坐标单位代价 $1/P_0$，其余坐标给 $P_0^{-2r}$。故平均代价为 [每个坐标恰有一半的字母为深](/proof/notes?file=src%2FNew%2FTwistedHecke%2FDeepFormCost.lean#l13-twistingdatasum_deepindicator)

$$
\frac{Ln}{2k}\left(\frac{2r}{P_0}+\frac{k-2r}{P_0^{2r}}\right)
\le Ln\left(P_0^{-2r}+\frac{r^2}{kP_0}\right)\le z .
$$

加上每项的初次计数，再乘单项式总数，得到 $\sum_{d<M}\dim V_d\le(1+z)m_n^L$。 [Lean 源码 · 对坐标置换平均并代入深变量个数](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=233#L223)

[Lean 源码](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=233#L210)
