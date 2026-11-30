# 用旗标、交错锥与单项式平均控制模 $p$ 维数

### L24 剩余域有限时 parahoric 的指数

parahoric 是剩余域上的抛物子群在约化映射下的逆像，因此包含约化映射的核。剩余域有限，约化目标的一般线性群有限，核的指数有限，所以包含该核的 parahoric 也有有限指数。 [Lean 源码 · 从约化映射的核传递有限指数](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=25#L24)

### L29 index_borel_le

设有限域有 $q$ 个元素。按列依次选择线性无关的向量，$\mathrm{GL}_k$ 有 $\prod_{i=0}^{k-1}(q^k-q^i)$ 个元素。下三角可逆矩阵至少包括将 $k$ 个对角元各自在 $q-1$ 个单位里选择、严格下三角元在 $q$ 个域元素中任取的全部矩阵。所以其阶至少为 $(q-1)^k q^{k(k-1)/2}$。除去这一因子，得下三角子群的指数至多为 $\prod_{j=1}^k(q^j-1)/(q-1)$。 [Lean 源码 · 将下三角坐标注入子群并除以其阶](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=38#L27)

### L43 TwistingData.excessCone

固定分块点 $a'$。考察每个字母和每对相邻坐标 $b,b+1$ 的超额线性形式。要求它在跨越分块边界 $b+1=a'$ 时至多为 $h$，在同一块内部时至多为零。满足全部条件的实数组组成这里的锥约束区域。 [Lean 源码 · 按相邻坐标是否跨块取阈值](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=44#L40)

### L49 TwistingData.finrank_excessCond_le_volume

设系数域特征为 $p$，$a'=a+1$。令 $V$ 为每个字母次数均为 $n$ 的形式中满足系数消失条件的空间。对每次 Levi 平移，凡相对于跨块根 $(a,a')$ 在某字母上的超额超过 $h$，对应系数均为零。令 $\mathcal L$ 为两块的 Levi，$\mathcal I$ 为保持完整旗标的 Iwahori，取 $\mathcal L\cap\mathcal I$ 在 $\mathcal L$ 中的陪集代表 $R$，其中含单位。要证 $\dim V$ 至多为 $|R|$ 乘放宽阈值 $h+L(k+1)$ 后的交错区域体积。 [Lean 源码 · 空间和区域的维数不等式](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=51#L46)

**将维数变成细网格上的系数计数。** 取 $m=q^t$，格点余类 $u$ 遍历每个坐标小于 $m$ 的非负整数数组。对各字母，把 $u$ 在坐标 $a$ 补若干个 $m$，使所得指数 $\gamma(u)$ 保持原余类，且每个字母的总次数介于 $km$ 和 $(k+1)m$。给每个余类任取 $F_u\in V$，构造

$$
\Pi(X)=\sum_u X^{\gamma(u)}F_u(X^m).
$$

不同 $u$ 的项有不同的指数余类，因此只要有一个 $F_u$ 非零，$\Pi$ 就非零。字母嵌入经 $q^t$ 次 Frobenius 回到自身，且特征为 $p$，所以群的线性代入与 $X\mapsto X^m$ 交换。任一非零平移系数的指数可写成 $\alpha=m\delta+\varepsilon$，其中 $\delta$ 来自某个平移后的 $F_u$，$\varepsilon$ 来自平移后的 $X^{\gamma(u)}$。因而 $\alpha/m$ 的各字母总次数在 $[n+k,n+k+1]$。 [Lean 源码 · 余类补足、非零性、不动 Frobenius 及指数分解](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=102#L67)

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

设 $a'=a+1$，取 $u_b=2P_0^{2(a-b)}$ 当 $b\le a$，其余取 $0$。令 $\nu_{b,s}=u_b$ 在偶字母上，$P_0u_b$ 在奇字母上。则 $\sigma=L_1\nu$ 在偶字母处为 $(P_0^2-1)u_b$、在奇字母处为零，各坐标均在 $[0,P_0^{3a'}]$。因为 $u_b=P_0^2u_{b+1}+2\mathbf1_{b+1=a'}$，上一条中的 $\beta_{u_i}-D_i$ 在偶字母为 $-2\mathbf1_{b+1=a'}$，在奇字母则为 $-P_0(u_b-u_{b+1})$。两处都非正，且在跨块处至多为 $-2$。乘 $1-1/q\ge4/5$ 后，跨块处至多为 $-1$，故 $\sigma$ 落在阈值 $-1$ 的区域。 [Lean 源码 · 构造几何级数坐标并逐字母验证](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=145#L129)

### L149 volume_sum_mem_Icc_le

设 $d\le D$。当 $d\le0$，非负坐标的总和条件只可能给出空集或一点，体积为零。否则 $D>0$。在一维中所考察的区间长度至多为 $1$。对 $n+1$ 维固定第一个坐标 $x\in[0,d]$，余下 $n$ 个坐标的总和在 $[d-x-1,d-x]$。由归纳，其截面体积至多为 $(d-x)^{n-1}/(n-1)!$。积分得 $d^n/n!\le D^n/n!$，即所需界。 [Lean 源码 · 按第一坐标切片并积分](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=159#L147)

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

将维数上界中的区域平移，方向取阈值 $-1$ 的非负向量 $\sigma$，乘数为 $h+L(k+1)$。超额权是线性的，平移后跨块阈值从 $h+L(k+1)$ 降到零，块内不等式保持。非负性保持，每字母的薄层总和上界增加该字母的平移量。由于 Levi 和 Iwahori 都包含于分块 parahoric $\mathcal P$，有
$[G:\mathcal P][\mathcal L:\mathcal L\cap\mathcal I]\le[G:\mathcal I]$。
约化后右侧至多为有限域旗标数的乘积界。零阈值的超额锥在 $L_1$ 下由上一节的望远镜恒等式识别为交错锥，所以旗标数的乘积因子与交错锥的体积比例抵销，只留下整个平移薄层的体积。 [引用引理 · 交错锥所占的体积比例](/proof/notes?file=src%2FNew%2FTwistedHecke%2FInterlacingCone.lean#l111-prod_mul_volume_inter_slab) · [Lean 源码 · 作平移、比较群指数并代入体积](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=203#L179)

每字母的总和上界至多为 $n+k+1+(h+L(k+1))kP_0^{3r}\le n+n/h\le ne^{1/h}$。按字母相乘，薄层体积至多为 $(n^{k-1}/(k-1)!)^L e^{L(k-1)/h}$。设 $m_n=\binom{n+k-1}{k-1}$ 是每字母的单项式数，它至少为 $n^{k-1}/(k-1)!$。大小条件给出 $L(k-1)/h\le\kappa/2\le1/2$，故 $e^{L(k-1)/h}\le1+\kappa$。所以 $[G:\mathcal P]\dim V\le(1+\kappa)m_n^L$。 [Lean 源码 · 切片体积、二项式和指数比较](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=197#L189)

[Lean 源码](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=203#L173)

### L210 TwistingData.sum_finrank_deepForms_le

大小条件给出 $P_0^{3r}\le n<P_0^\ell$，因此 $2r<L=2\ell$，可用深形式的高权单项式引理。若 $\beta$ 的代价为 $C(\beta)$，则 $V_d$ 到所有 $C(\beta)\ge d$ 的系数的限制为单射，因为其核中的非零形式会违反该引理。因此对 $d<M$ 求和时，一个单项式至多被计入 $1+C(\beta)$ 次。 [引用引理 · 深形式有高代价项](/proof/notes?file=src%2FNew%2FTwistedHecke%2FDeepFormCost.lean#l21-twistingdataexists_le_weight_of_mem_deepforms) · [Lean 源码 · 取高代价坐标并交换计数次序](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=224#L205)

在所有多齐次单项式中，坐标置换保持计数，所以每个字母的每个坐标的平均指数为 $n/k$。每个坐标又恰有 $L/2$ 个深字母。按前 $2r$ 个和其余坐标各自的代价，平均值为

$$
\frac{Ln}{2k}\left(\frac{2r}{P_0}+\frac{k-2r}{P_0^{2r}}\right)
\le Ln\left(P_0^{-2r}+\frac{r^2}{kP_0}\right)\le z .
$$

加上每项的初次计数，再乘单项式总数，得到 $\sum_{d<M}\dim V_d\le(1+z)m_n^L$。 [Lean 源码 · 对坐标置换平均并代入深变量个数](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=233#L223)

[Lean 源码](/?file=src%2FNew%2FTwistedHecke%2FCounting.lean&view=source&end=233#L210)
