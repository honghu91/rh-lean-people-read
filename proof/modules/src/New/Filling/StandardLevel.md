# 有限位标准格层与逐层测度

令 $A$ 为有限位的半局部代数，$R$ 为其整环。加法 Haar 测度归一化为 $\operatorname{vol}(R)=1$。记 $\mathrm{md}(a)$ 为乘以单位 $a\in A^\times$ 的体积倍数，$\nu$ 为反自伴部分的 Haar 测度，$\delta$ 为将自伴元素乘到反自伴部分的固定反自伴单位。格基中的 Gram 矩阵记为 $J_{\mathrm{lat}}$，双曲对数为 $o=\varrho$，$n=o+1$。

## 尾向量与二次曲面的测度

### L21 tailVector

设 $\pi\in A^\times$，$N=\pi\bar\pi$。给定中间正定坐标 $x$ 及参数 $t$，取标准基中的向量 $x-(t/N)z$，再乘有限位格基矩阵的逆，所得为尾向量。 [Lean 源码 · 尾向量的格基坐标](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=22#L20)

### L28 form_tailVector

换基保持配对。$x$ 和 $z$ 正交，$h(z,z)=-N$，所以该尾向量的自配对为 $x^*x-t\bar t/N$。它与 $z$ 配对得 $(-N)(-t/N)=t$。格基仍含同一个 $z$，故这也是 $J_{\mathrm{lat}}$ 乘尾向量后的 $z$ 坐标。 [Lean 源码 · 用格基 Gram 等式还原两个配对](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=32#L27)

### L34 continuous_tailVector

尾向量是 $(t,x)$ 经固定矩阵的线性组合，矩阵项的加法与乘法连续，因此该映射连续。 [Lean 源码 · 尾向量是连续线性坐标表达式](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=35#L34)

### L40 HyperbolicBasis.eventually_mass_near_quadric_le

令 $\Phi$ 连续、非负且有紧支撑，记 $\mu_\lambda$ 为自配对等于 $\lambda$ 的二次曲面测度。若 $c>\int\Phi\,d\mu_{-N}$，弱连续性给出 $-N$ 的一个邻域，在其中 $\int\Phi\,d\mu_\lambda\le c$。所以只要可测集 $S$ 包含于足够小的零邻域，满足 $\lambda+N\in S$ 的曲面就具有同一上界。 [Lean 源码 · 曲面分解随参数连续，取得统一上界](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=48#L37)

将 $(x,t)$ 换成尾向量坐标。格基换基的中间逆矩阵行列式为 $\bar\pi$，而 $t\mapsto-t/N$ 的行列式为 $-1/N$，故变换的模数为 $\mathrm{md}(\pi)^{-1}$。旧坐标的积分等于新坐标积分乘以 $\mathrm{md}(\pi)$。根据尾向量配对公式，原条件 $x^*x-t\bar t/N+N\in S$ 正好是新坐标中 $h(e,e)+N\in S$。 [Lean 源码 · 换坐标的行列式和原积分的指标函数](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=61#L49)

再按自配对参数分解。令 $\Gamma=\delta\lambda$，则允许的反自伴参数是 $\delta(-N)+\{\Gamma':\delta^{-1}\Gamma'\in S\}$。平移不改 $\nu$ 的测度，而每个参数上的 $\Phi$ 积分至多 $c$。乘以换基因子，得上界 $\mathrm{md}(\pi)\,\nu\{\Gamma':\delta^{-1}\Gamma'\in S\}\,c$。 [Lean 源码 · 将曲面逐参数积分并平移反自伴变量](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=56#L49)

[Lean 源码](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=61#L40)

## 整格层及其存在

### L70 Level.congGroup

层的主同余子群 $K(g)$ 由整酉矩阵中满足 $g^{-1}(u-I)$ 逐项整的矩阵组成。这里 $g\in A^\times$ 是层的模数。 [Lean 源码 · 主同余子群的定义](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=70#L68)

### L75 IntegralPlace.IsLatticeLevel

格层要求 $J$ 幺模、选用的基及自伴模数 $g$ 整。盒取整酉群 $K$，向量球取 $R^r$，位置集取所有幺幂元的共轭再右乘 $K(g)$。顶层两种测度中，中间正定酉群的测度给 $K$ 质量一，二次曲面所对应的测度给 $K$ 至少 $\operatorname{vol}(R^\times)$。此外要求有自配对为零的向量 $u$，使 $h(u,\cdot)$ 提取 $z$ 坐标。 [Lean 源码 · 格层的整性、位置和测度条件](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=82#L72)

### L86 IntegralPlace.IsStdLevel

标准格层额外要求中间有 $m+1$ 对双曲基向量，并满足 $\zeta_R(m)^n\le1+2^{-n}$、$m<9n$ 与 $|\iota|\ge13n$。还要求该酉群有左右不变的 Haar 测度。 [Lean 源码 · 标准层的额外假设](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=88#L84)

### L95 IntegralPlace.exists_isLatticeLevel

假设 $N$ 与 $g$ 整且自伴，$k=|\iota|+2m+1$。在格基的中间空间中，由特殊列 $x_{k_0}/\bar\pi+z/N$ 所对应的格基指标和 $z$ 构成的 Gram 块是

$$
\begin{pmatrix}0&-1\\-1&-N\end{pmatrix}.
$$

该块自身由格基形式给定。取整迹一元 $\tau$，用列变换 $\begin{pmatrix}-1&-N\tau\\0&1\end{pmatrix}$ 将它化为标准双曲平面。其余 $k-1$ 个单位坐标中保留 $|\iota|$ 个正交列，每两个配成一对。对每对用列 $(e_i+c e_j,\ \tau e_i-\bar\tau c e_j)$，其中 $c\in R^\times$ 满足 $c\bar c=-1$。两列自配对均为零，交叉配对为 $\tau+\bar\tau=1$，行列式 $-c$ 是整单位。由此得到整数基中的 $m+1$ 对额外双曲列。 [Lean 源码 · 构造整数换基并逐块验证 Gram 矩阵](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=107#L95)

特殊格基列的相反数 $x$ 是各向同性的，且 $h(x,\cdot)$ 正是 $z$ 坐标函数。利用上一步的双曲坐标，将 $h(e,e)=h(z,z)$ 的曲面用平坦坐标 $(t,w,a)$ 参数化，其中 $t$ 是 $z$ 坐标，$a$ 反自伴。对几乎处处的参数，$t$ 是 $A$ 的单位。Eichler 轨道公式给出一个可测的酉群元素 $u_e$，使 $u_e e=z$，且 $u_e$ 固定较低各层。因此将参数测度推出得到 $\theta$，其沿 $u_e\mapsto u_e^{-1}z$ 的像正是曲面测度。 [引用引理 · 用 Eichler 公式实现指定的轨道点](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean#l263-integralplaceexists_eichler_orbitpoint_eq) · [Lean 源码 · 构造曲面的可测截面及推出测度](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=126#L108)

当 $t\in R^\times$ 且其他参数整，平坦坐标的向量整，Eichler 公式中用于除法的 $t$ 也是整单位。所以构造出的 $u_e$ 整。逆矩阵由幺模的整 Gram 矩阵和 $u_e^*$ 给出，也整。因此这些参数都被送到 $K$，得到 $\theta(K)\ge\operatorname{vol}(R^\times)$。 [Lean 源码 · 将整参数的像纳入整酉群](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=142#L134)

对中间酉群 $\mathcal H$ 取右 Haar 测度，归一化使 $K\cap\mathcal H$ 质量为一，并将它推出到全群。若两个 $h,h_0\in\mathcal H$ 都有幺幂元使 $u h y$、$u_0 h_0 y$ 落在 $K$，将两式相除并分解为幺幂因子乘 $\mathcal H$ 因子，得到 $h_0h^{-1}\in K\cap\mathcal H$。因此满足该条件的 $h$ 都在同一右陪集中，质量至多一。结合整球、紧的整酉群、主同余位置集与前述各向同性向量，得到所需格层。 [Lean 源码 · 正定酉群测度的归一化与陪集界](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=136#L115)

[Lean 源码](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=142#L95)

## 大小分层及配对值的控制

### L148 IntegralPlace.IsStdLevel.gauge

给定整且自伴的 $A$ 中单位 $\alpha$，令 $B_j=\{x:\alpha^j x\in R\}$，$\Lambda=2/\mathrm{md}(\alpha)$。这些集合紧，按乘法满足 $B_jB_l\subseteq B_{j+l}$，且被共轭保持。层的数据整，故符合大小一的要求。整环体积为一，所以 $\operatorname{vol}(B_j)=\mathrm{md}(\alpha)^{-j}$。若 $u\in A^\times\cap B_j$，$\alpha^ju$ 整，故 $\mathrm{md}(u)\le\mathrm{md}(\alpha)^{-j}\le\Lambda^j$。二次锥的体积估计对缩放单位 $\alpha^j$ 给出 $\zeta_R(m)$ 乘同类模数幂。由 $\zeta_R(m)\le2$ 和双曲维数上界，这些幂都被所需的 $\Lambda^{99n(j+1)}$ 控制。 [Lean 源码 · 定义大小集合并检查体积及锥测度](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=196#L148)

余下要为一族配对值找共同可积上界。设 $x\in K$，位置 $p=y^{-1}uy\,a$，其中 $u\in\mathcal U$、$a\in K(g)$。记 $P_0$ 为中间正交基列，$N_0=y x^{-1}P_0$。给定矩阵 $V_0$ 表示额外的 $o$ 个方程，令 $W$ 为满足 $V_0w=0$ 且 $x^{-1}P_0 w,\,(xp)^{-1}P_0w$ 构成近对的 $w$。这里近对是第一向量整、差除以 $g$ 后整。将 $V_0$、$N_0$ 的对偶双曲行、$(u^{-1}-I)N_0$ 的上半双曲行叠成矩阵，用整可逆列变换使这些行在尾部列全为零。将尾部列写成矩阵 $Y$。对任意整系数 $t$，$V_0Yt=0$，且幺幂矩阵的其余行形状给出 $(u^{-1}-I)N_0Yt=0$。于是 $(xp)^{-1}P_0Yt=a^{-1}x^{-1}P_0Yt$，由主层条件可知二者确为近对。所以 $Y R^{\dim t}\subseteq W$。 [引用引理 · 用整列变换清除指定列](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean#l85-isvaluationpairexists_mul_clear_cols) · [Lean 源码 · 构造 $W$ 中的自由整列](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=176#L157)

对给定向量 $v$，取 $p_v=Y^*v$，令 $\phi(v)$ 为使 $c p_v$ 成为整向量的标量 $c$ 的体积，按源码在指定坐标非单位时取无穷。若指定坐标为单位，内容引理给出标量 $d$，使上述整性条件是 $c\in d^{-1}R$，且 $d$ 可写成 $p_v$ 各项的整线性组合。由于 $W$ 含 $Y R^{\dim t}$，配对 $v^*W$ 含 $\bar d R$，故其体积倒数至多 $\mathrm{md}(d)^{-1}=\phi(v)$。 [引用引理 · 选取向量内容与整线性组合](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean#l195-integralplaceexists_content "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 配对值的体积倒数上界](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=180#L177)

两个近对的配对之差除以 $g$ 仍整。确实，写 $z_2=z_1-gb$、$z_2'=z_1'-gb'$，则

$$
g^{-1}\bigl(h(z_1,z_1')-h(z_2,z_2')\bigr)
=h(z_1,b')+h(b,z_1')-g h(b,b')\in R.
$$

因此若标量 $c$ 所乘的配对对所有 $w\in W$ 都可写成该类差值，则在 $w$ 取 $Y$ 的列时，必有 $c p_v$ 整。该标量集合的体积也至多 $\phi(v)$。余下对 $\phi(v)^s$ 在 $\alpha^j v$ 整的区域积分，其中 $s=\mathrm{volumeExponent}$。自由尾列有 $s+m+5$ 个，内容积分引理给出 $\zeta_R(m)\mathrm{md}(\alpha)^{-j(|\iota|-s)}$。因 $|\iota|-s=3o+m+5$ 且 $m<9n$，这个值至多 $\Lambda^{99n(j+1)}$。 [Lean 源码 · 近对差配对的整性与共同上界](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=188#L180) · [引用引理 · 内容函数的幂在整格上的积分](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean#l216-integralplacelintegral_contentindex_pow_le)

## 主同余子群在逐层卷积中的质量

### L200 IntegralPlace.IsStdLevel.heisenbergMeasure_eq_floorModulus

在第 $a<o$ 层，将 Heisenberg 元写成自由向量参数 $v$ 和反自伴参数 $s$。设允许左乘来自较低层的某个 $u$。若修正后的矩阵在 $K(g)$ 中，从其 $e_a^*$ 列应用逐层参数公式，得到 $v/g$ 整且 $(s-\tau h(v,v))/g$ 整。由 $v/g$ 整及 $J$、$\tau$、$g$ 整，$\tau h(v,v)/g$ 也整，故 $s/g$ 整。反过来，若这两个参数均在 $g$ 倍整格中，直接展开 Heisenberg 矩阵可知其与恒等之差被 $g$ 整除，取较低层修正为一即可。 [引用引理 · 从指定列恢复 Heisenberg 参数](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l21-sizemem_vecsofsize_of_heisenbergelem) · [Lean 源码 · 同余条件等价于两个参数都被 $g$ 整除](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=216#L200)

自由向量有 $k+1+2(o-a-1)$ 个 $A$ 坐标，每个整格乘 $g$ 的体积为 $\mathrm{md}(g)$。反自伴坐标因 $g$ 自伴，其体积倍数为 $\mathrm{md}(g)^{1/2}$。坐标测度取乘积，所以该层的质量正是

$$
\mathrm{md}(g)^{\,k+1+2(o-a-1)+1/2}.
$$

[Lean 源码 · 按自由坐标及反自伴坐标相乘](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=207#L203)

### L218 IntegralPlace.IsStdLevel.ascConv_unitaryLevel

对前 $j$ 层的递增卷积按 $j$ 归纳。空卷积在恒等处，主层质量为一。增加第 $j$ 层时，将进入主同余群的条件分成较低幺幂修正的存在性及这一层的参数限制。前者由展开引理给出已有卷积的主层质量，后者按上一条给出第 $j$ 层的模数因子。因此总质量是前 $j$ 个因子的乘积。 [Lean 源码 · 卷积展开及模数因子的逐层相乘](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=221#L218)

### L223 IntegralPlace.IsStdLevel.unfold_besselU

对 $\theta$ 测度下的一个点 $y$，考察哪些幺幂元 $u$ 使 $uyc\in K(g)$。若存在一个这样的元，整组解是 $\mathcal U\cap K(g)$ 的一个右陪集，所以在幺幂测度下质量等于主层幺幂部分的质量。若无解，内层质量为零。用卷积展开引理将此观察乘上 $\theta$ 的对应位置测度，再用前 $o$ 层的质量公式，得到源码的乘积等式。 [Lean 源码 · 把幺幂卷积分解成主层质量与可到达位置](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=226#L223)

### L230 IntegralPlace.IsStdLevel.groupMeasure_boxSet_le

群测度是幺幂卷积与上方各层测度的卷积。对单位模数 $g=1$ 应用上一条，幺幂部分的主层质量为一。因此 $M(K)$ 由上方测度对可经幺幂移动到 $K$ 的点的质量给出。取 $\alpha=1$，大小集合均为 $R$。二次锥估计和整环归一化给出每层的质量上界 $\zeta_R(m)$。对 $n$ 层应用上方测度的乘积估计，得 $M(K)\le\zeta_R(m)^n\le1+2^{-n}$。 [引用引理 · 每层质量上界给出塔测度的乘积上界](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l41-leveluppermeasure_isnear_le) · [Lean 源码 · 取单位层并应用理想 zeta 界](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=235#L228)

### L240 IntegralPlace.IsStdLevel.le_stackMeasure_boxSet

若 $\sigma,\eta$ 是两个卷积因子，因为 $K$ 是子群，$\sigma(K)\eta(K)\le(\sigma*\eta)(K)$。从顶层开始，$\mathcal H$ 的归一化质量为一，曲面层给出至少 $\operatorname{vol}(R^\times)$。这给出 $l=o,i=0$ 时的起点。 [Lean 源码 · 以整子群上的乘积集合下界卷积](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=245#L240)

向下增加一层，取单位模数，两个出现的 Heisenberg 因子在 $K$ 上的质量均为一。Weyl 测度的参数限制在 $R^\times$ 时，Weyl 元及其逆均整，且积分密度至少为一，所以该因子在 $K$ 上有质量至少 $\operatorname{vol}(R^\times)$。逐层应用卷积下界，得在 $l+i=o$ 时 $M_{l,i+2}(K)\ge\operatorname{vol}(R^\times)^{i+1}$。 [Lean 源码 · 向下归纳，每次加入一个整单位体积因子](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=253#L246)

[Lean 源码](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=253#L240)

### L255 层卷积测度是 Haar 测度

整个层卷积已知右不变，因此等于所给左右不变 Haar 测度的某个非负扩展实数倍。卷积测度非零，所以比例系数非零。整酉群 $K$ 紧且开，在 Haar 测度下有正的有限质量。上面的有限上界排除比例系数为无穷。所以比例系数严格为正且有限，卷积测度本身就是 Haar 测度。 [引用引理 · 卷积测度右不变且非零](/proof/notes?file=src%2FNew%2FRealPlace%2FLevelGauge.lean#l178-levelstackmeasure_mconv_dirac "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 用 $K$ 的有限质量确定比例系数](/?file=src%2FNew%2FFilling%2FStandardLevel.lean&view=source&end=258#L255)
