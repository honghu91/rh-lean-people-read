# 填充定理的对象、换基与截断

记 $o=\varrho$、$n=o+1$、$f=|\Sigma_\infty(E)|$、$k=|\kappa|$。有理框架是 $f_a=e_a$（$0\le a<o$）与 $f_o=z$。用 $K$ 表示有限阿代尔整格稳定子，$K(g)$ 表示主同余子群，$\mathcal U_0\subset\mathcal U$ 表示逐个固定框架向量的幺幂子群。下面给出这些对象的定义，再证明换基公式、离散性与可测截断的存在。

框架盒的分割由逐项的整 Eichler 修正构造。满足截断条件的框架还能用格点分离估计计数。 [盒分割构造](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l453-fillingisboxpartition_epsilon) · [框架计数证明](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l513-fillingtsum_classcutoff_box_le)

## 群、格与约化

### L22 Filling

数据 $S$ 给定 CM 域 $E$ 上方满足分裂条件的有理素数 $N$，以及整有限伊代尔 $\bar\pi$，满足 $N=\pi\bar\pi$，其中 $\pi$ 是其共轭。每个位点的两个共轭分量至少有一个是单位，且 $\bar\pi$ 的非单位分量只在 $N$ 上方。数据还给定两个辅助素数 $q_i$ 及其上选定的位点。每组有 $f$ 个位点，所有选定位点互异，且选定集合不含其中任何位点的共轭。它还给定满足 $\bar\varpi=-\varpi$ 的不同理想生成元 $\varpi$、列的有限阿代尔层 $K_c$、各无穷位的 Bessel 系统，以及关于 $b,o,k,N,q_i$ 的大小假设。列层有限，且每个类的自同构群平凡。 [Lean 源码 · 数据与假设](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=58#L19)

### L70 Filling.g

置 $g=q_0q_1$。这是主同余层所用的整数。 [Lean 源码 · 模数](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=70#L69)

### L74 Filling.ratMiddle

中间空间 $X_0\oplus Ez$ 在标准基的 Gram 矩阵为 $\operatorname{diag}(I_k,-N)$。将整数项映到系数环 $R$ 得到 $\mathrm{ratMiddle}(R)$。 [Lean 源码 · 标准基的中间块](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=74#L72)

### L78 Filling.latMiddle

在有限位把一个中间基向量 $x_{k_0}$ 换成 $x_{k_0}/\bar\pi+z/N$，其余基向量保持原样。$\mathrm{latMiddle}$ 是该格基的中间 Gram 块。 [数学证明 · 格基中的 Gram 矩阵](/proof/notes?file=src%2FNew%2FFilling%2FEichlerFlag.lean#l45-gram_bessellatticebasis) · [Lean 源码 · 格基的中间块](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=78#L76)

### L82 Filling.G

$G(R)$ 是保持中间块 $\mathrm{ratMiddle}(R)$ 与 $o$ 对双曲基向量所组成形式的酉群。 [Lean 源码 · 标准基中的群](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=82#L80)

### L86 Filling.GFin

$G_{\mathrm{fin}}$ 是同一个有限阿代尔酉群在格基中的写法，其形式使用 $\mathrm{latMiddle}(\mathbb A_{E,f})$。 [Lean 源码 · 有限阿代尔群的格基](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=86#L84)

### L91 Filling.GRes

记 $r=2o+k+1$。有限群 $G_q$ 是每个 $q_i$ 上所选位点 $w$ 的 $\mathrm{GL}_r(\kappa(w))$ 的直积。此处 $\kappa(w)$ 表示位点 $w$ 的剩余域。 [Lean 源码 · 有限剩余域上的直积](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=91#L88)

### L95 Filling.BesselCoord

令 $I_v$ 为第 $v$ 个 Bessel 系统的坐标索引集。全局索引集 $I=\prod_v I_v$，每个索引在各处各选一个坐标。 [Lean 源码 · Bessel 坐标的直积](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=95#L93)

### L99 Filling.Classes

列类集是中间正定酉群的双陪集

$$
\mathcal C=U(X_0)(E^+)\backslash U(X_0)(\mathbb A_f)/K_c,
$$

其中 $E^+$ 是 $E$ 的全实子域，有限阿代尔群按源码中的标准空间表示。 [Lean 源码 · 双陪集定义](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=99#L97)

### L107 Filling.frameProducts

对 $\gamma\in G(E)$，置 $Z(\gamma)_{ab}=h(f_a,\gamma f_b)$。所有框架判别量都以这个大小为 $n\times n$ 的矩阵为起点。 [Lean 源码 · 框架内积矩阵](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=107#L105)

### L111 Filling.latStabilizer

$K=G_{\mathrm{fin}}\cap\mathrm{GL}_r(\widehat{\mathcal O}_E)$，即矩阵及其逆的各项都在有限整阿代尔中的酉矩阵。 [Lean 源码 · 整格的稳定子](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=111#L109)

### L115 Filling.reduction

对 $u\in K$，在每个所选位点对矩阵项取剩余类。$u^{-1}$ 同样整，约化后的逆矩阵仍是逆，所以约化定义乘法同态 $K\to G_q$。 [Lean 源码 · 逐位点的群同态](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=116#L113)

### L120 Filling.principalLevel

把约化同态的核嵌入 $G_{\mathrm{fin}}$，得到 $K(g)$。因而 $u\in K(g)$ 当且仅当 $u\in K$ 且其所有选定位点的约化均为单位矩阵。 [Lean 源码 · 主同余子群](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=120#L118)

### L124 Filling.reducedImage

给定 $G_{\mathrm{fin}}$ 的子群 $A$，$\overline A$ 定义为 $A\cap K$ 在 $K\to G_q$ 下的像。 [Lean 源码 · 整点部分的约化像](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=124#L122)

## 无穷位规范化

### L128 Filling.kappa

对 $v\in\Sigma_\infty(E)$，令 $\Phi_v:E\hookrightarrow\mathbb C$ 为所选嵌入，置

$$
\kappa_v=\Re\!\left(\frac{g\Phi_v(\varpi)}{2\pi i}\right).
$$

[Lean 源码 · 实缩放参数](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=128#L126)

### L132 Filling.basisScale

令 $s_{v,a}=\kappa_v^{o-a}/\sqrt N$（$0\le a\le o$）。在 $v$ 处将 $e_a$ 乘以 $s_{v,a}$、将 $e_a^*$ 乘以 $s_{v,a}^{-1}$、将 $z$ 乘以 $s_{v,o}=N^{-1/2}$，$X_0$ 的坐标不缩放。 [Lean 源码 · 逐块定义基缩放](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=133#L130)

### L138 Filling.map_splitGram_ratMiddle

标准 Gram 矩阵的非零项只有中间块的 $1,-N$ 和双曲对的 $1$。任意交换环同态保持 $0,1$ 和整数像，因此逐项映射 Gram 矩阵，得到目标环中同一标准形式的 Gram 矩阵。 [Lean 源码 · 环同态保持标准形式](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=139#L138)

### L142 Filling.selfDualChar

有限阿代尔的加法特征取 $x\mapsto\psi_f(-x/\varpi)$，其中 $\psi_f$ 是所用的标准有限加法特征。 [数学证明 · 整阿代尔的自对偶性](/proof/notes?file=src%2FNew%2FFilling%2FLevelBridge.lean#l142-forall_selfdualchar_mul_eq_one_iff) · [Lean 源码 · 加法特征的缩放](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=142#L141)

### L144 Filling.varpi_ne_zero

数域的不同理想非零。如果 $\varpi=0$，则 $\varpi$ 生成的理想为零，与定义中的生成条件矛盾。故 $\varpi$ 在 $E$ 中也非零。 [引用引理 · 不同理想生成元非零](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FZpowSum.lean#l28-ne_zero_of_differentideal_eq_span) · [Lean 源码 · 用于所选 $\varpi$](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=145#L144)

### L148 Filling.frameScaleSq

记 $s_{v,a}^2=\kappa_v^{2(o-a)}/N$，用于框架行列式的缩放与幺幂体积。 [Lean 源码 · 框架缩放的平方](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=148#L147)

### L152 Filling.frameScaleProd

将框架缩放按幺幂坐标所需的次数相乘，定义

$$
P=\prod_{v}\prod_{a=0}^{o}(s_{v,a}^2)^{k+2(o-a)}.
$$

[Lean 源码 · 无穷位与框架指标的乘积](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=152#L150)

### L156 Filling.unipCovolume

令 $D=\sum_{a=0}^{o-1}(k+1+2a)=o(k+o)$，$V_f=\operatorname{vol}(\widehat{\mathcal O}_E)$，$\Delta_E=|\operatorname{disc}(E)|$。共体积常数为

$$
\nu=\left(\frac{g^{2D+o}}{N^k}\right)^f
\frac{\Delta_E^{o/4}}{V_f^D P}.
$$

[Lean 源码 · 共体积常数的定义](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=157#L154) · [数学证明 · 从有理幺幂格计算该共体积](/proof/notes?file=src%2FNew%2FFilling%2FUnipotentCovolume.lean#l24-fillinglintegral_classcutoff_eq_unipcovolume)

### L161 Filling.siegelConst

Siegel 常数为

$$
c_*=\left(\frac{\pi^k}{(k-1)!\,N^k}\right)^f\Delta_E^{1/4} V_f^k
=\left(\frac{(2\pi)^k\,\mathrm{rd}_E^{1/2-k}}{(k-1)!\,N^k}\right)^f .
$$

第二式使用 $V_f=2^f/\sqrt{\Delta_E}$ 与 $\mathrm{rd}_E=\Delta_E^{1/(2f)}$。 [整有限阿代尔的体积](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean#l21-vol%C3%B4) · [Lean 源码 · Siegel 常数](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=162#L159)

### L167 Filling.termDisc

若 $D_j$ 为 $Z(\gamma)$ 的前 $j$ 阶主子式，则项的判别量为

$$
\mathfrak g(\gamma)=D_{o+1}\overline{D_{o+1}}-N^2D_o\overline{D_o}.
$$

[两个前导子式的组合](/proof/notes?file=src%2FNew%2FFilling%2FEichlerFlag.lean#l43-framedisc) · [Lean 源码 · 用于 $\gamma$ 的框架矩阵](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=167#L164)

### L169 Filling.basisScale_besselFrame

框架中的非末项是 $e_a$，其缩放由双曲部分的定义给出。在末项 $z$ 处指数 $o-o=0$，缩放也等于 $s_{v,o}=1/\sqrt N$。故整个框架统一按 $s_{v,a}$ 缩放。 [Lean 源码 · 框架各项的统一取值](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=170#L169)

### L172 Filling.coe_kappa

$\Phi_v$ 将域的共轭对应到复共轭，所以 $\overline{\Phi_v(\varpi)}=\Phi_v(\bar\varpi)=-\Phi_v(\varpi)$。分母 $2\pi i$ 在共轭下也变号，$g$ 为实数。商与其共轭相同，等于其取实部后的复数像。 [Lean 源码 · 商在共轭下不变](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=173#L172)

### L175 Filling.kappa_ne_zero

$g$ 是两个素数的乘积，$\Phi_v(\varpi)\ne0$，$2\pi i\ne0$。用上条的复数表达式，得 $\kappa_v\ne0$。 [Lean 源码 · 因子逐一非零](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=175#L175)

### L177 Filling.frameScaleSq_pos

$N$ 为素数，故 $N>0$。由 $\kappa_v\ne0$，$\kappa_v^{o-a}$ 非零，其平方严格为正。于是 $s_{v,a}^2>0$。 [Lean 源码 · 平方除以正数](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=177#L177)

### L179 Filling.frameScaleProd_pos

乘积 $P$ 的各项为严格正实数的非负整数次幂，故 $P>0$。 [Lean 源码 · 两层有限正乘积](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=179#L179)

### L181 Filling.basisScale_ne_zero

全部基缩放属于 $1$、$s_{v,a}$、$s_{v,a}^{-1}$。因为 $\kappa_v\ne0$ 且 $\sqrt N>0$，三个类型的缩放都非零。 [Lean 源码 · 各基块的非零性](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=181#L181)

### L185 Filling.basisScaleGL

将这些非零缩放写在对角线上，得到可逆矩阵 $D_v$。 [Lean 源码 · 可逆对角换基矩阵](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=185#L183)

### L187 Filling.gram_basisScaleGL

在 $D_v^*J_ND_v$ 中，每个双曲配对项乘以 $s_{v,a}s_{v,a}^{-1}=1$，$X_0$ 上的单位块保持原值，$z$ 的对角项变为 $(-N)N^{-1}=-1$。所有零项仍为零，因此 $D_v^*J_ND_v=J_1$。 [Lean 源码 · 比较换基后的 Gram 项](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=188#L187)

## 各完成化中的像与振幅参数

### L192 Filling.latBasis

记 $L$ 为有限阿代尔上的可逆换基矩阵。它的列是在标准基中表示的格基，其中 $x_{k_0}$ 的替代向量为 $x_{k_0}/\bar\pi+z/N$。 [格基矩阵的显式构造](/proof/notes?file=src%2FNew%2FFilling%2FEichlerFlag.lean#l33-bessellatticebasis) · [Lean 源码 · 代入数据 $S$](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=192#L190)

### L196 Filling.toLatBasis

有 $L^*J_NL=J_{\mathrm{lat}}$。若 $A^*J_NA=J_N$，则 $(L^{-1}AL)^*J_{\mathrm{lat}}(L^{-1}AL)=J_{\mathrm{lat}}$。换回标准基的逆同态是 $B\mapsto LBL^{-1}$，故得到两个有限阿代尔酉群之间的同构。 [引用引理 · 格基的 Gram 矩阵](/proof/notes?file=src%2FNew%2FFilling%2FEichlerFlag.lean#l45-gram_bessellatticebasis) · [Lean 源码 · 格基换基群同构](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=197#L194)

### L201 Filling.ratToAdelic

将矩阵项沿 $E\hookrightarrow\mathbb A_E$ 对角嵌入。由标准 Gram 矩阵的映射公式，酉等式仍成立，因而得到群同态。 [Lean 源码 · 有理点到阿代尔点](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=201#L199)

### L205 Filling.adelicToInf

对每个无穷位 $v$ 取矩阵的 $v$ 分量 $A_v$，再写成 $D_v^{-1}A_vD_v$。因为 $D_v^*J_ND_v=J_1$，这个矩阵在 $G_1$ 中。将这些同态取直积，得到无穷位映射。 [Lean 源码 · 取分量后按 $D_v$ 换基](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=206#L203)

### L210 Filling.adelicToFin

先取有限阿代尔矩阵，再用 $L$ 写成格基坐标。两步都是群同态，所以复合也是群同态。 [Lean 源码 · 有限分量后转为格基](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=211#L208)

### L215 Filling.ratToInf

$\gamma\in G(E)$ 的无穷位像是 $\gamma_\infty=(D_v^{-1}\Phi_v(\gamma)D_v)_v$。 [Lean 源码 · 有理点的无穷位元组](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=215#L213)

### L219 Filling.ratToFin

$\gamma\in G(E)$ 的有限位像 $\gamma_{\mathrm{fin}}$ 是其有限阿代尔矩阵换到格基后的结果。 [Lean 源码 · 有理点的有限格基矩阵](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=219#L217)

### L223 Filling.inclHFin

将 $U(X_0)(\mathbb A_f)$ 嵌入 $G(\mathbb A_f)$，在 $X_0$ 的正交补上作用为恒等。然后换到格基，得到到 $G_{\mathrm{fin}}$ 的同态。 [Lean 源码 · 中间酉群的有限位嵌入](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=223#L221)

### L225 列双陪集有有限枚举

列层的有限类假设直接给出 $\mathcal C$ 有限。对这一有限类型取有限枚举，就能对列类求和或取其基数。 [引用定义 · 有限层的类有限性字段](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l36-hasfinitetype) · [Lean 源码 · 由有限性取枚举](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=225#L225)

### L229 Filling.h

对 $c\in\mathcal C$ 选一个双陪集代表，把它经中间酉群的有限位嵌入送到 $G_{\mathrm{fin}}$，记代表的像为 $h_c$。 [Lean 源码 · 类代表在大群中的像](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=229#L227)

### L233 Filling.termPosition

$\gamma$ 相对两列类 $c,c'$ 的有限位位置定义为 $h_c^{-1}\gamma_{\mathrm{fin}}h_{c'}$。 [Lean 源码 · 相对位置](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=233#L231)

### L237 Filling.termsOver

给定 $(c,s,c')$，只取有限位相对位置属于 $K$，且在 $K\to G_q$ 下约化为 $s$ 的有理 $\gamma$。 [Lean 源码 · 给定剩余类的位置纤维](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=237#L235)

### L240 Filling.classUnip

在 $\mathcal U(E)$ 中取满足 $h_c^{-1}u_{\mathrm{fin}}h_c\in K(g)$ 的点，得到有理幺幂群 $\mathcal U_c(g)$。 [Lean 源码 · 共轭主层的有理幺幂部分](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=241#L239)

### L244 Filling.classUnip₀

$\mathcal U^0_c(g)=\mathcal U_c(g)\cap\mathcal U_0$，即其中逐个固定框架向量的子群。 [Lean 源码 · 固定框架的交子群](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=244#L243)

### L247 Filling.boxSize

框架盒的半径取 $b^{2n^2}$。在分割函数有支撑且某无穷位位于截断区域时，该处每个 $y_v^{-1}f_a$ 的范数须在这个半径内。 [框架盒的定义](/proof/notes?file=src%2FNew%2FFilling%2FBesselSystem.lean#l36-framebox) · [Lean 源码 · 盒的半径](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=247#L246)

### L252 Filling.IsBoxPartition

一个盒分割函数 $\omega$ 可测，取值在 $[0,1]$，在 $\mathcal U_0$ 与 $\mathcal H$ 的无穷位左作用下不变。若 $\omega(y)\ne0$ 且第 $v$ 处满足截断条件，则 $y_v$ 在上述框架盒内。最后，若非负权 $a$ 在每个陪集 $\mathcal U_c^0(g)\gamma$ 上之和为 $1$，则

$$
\sum_{\gamma\in\mathcal U_c(g)} a(\gamma)\omega(\gamma_\infty y)=1
$$

对每个 $y$ 都成立。 [Lean 源码 · 可测性、支撑、不变性与和为一](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=255#L249)

### L259 Filling.besselFn

给定 $i=(i_v)_v\in I$，全局 Bessel 坐标为 $W_i(y)=\prod_vW_{v,i_v}(y_v)$。截断或完整版本由参数指定。 [Lean 源码 · 局部坐标相乘](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=259#L257)

### L263 Filling.besselKernel

核是以 $(i,j)\in I\times I$ 为坐标、坐标值为 $W_i(y)\overline{W_j(\gamma_\infty^{-1}y)}$ 的张量，配备有限维 Euclidean 范数。 [Lean 源码 · Bessel 核的两项](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=264#L261)

### L268 Filling.columnDim

一列的指标是一个类 $c$ 与一个 Bessel 坐标 $i$，所以列空间维数为 $D_c=|\mathcal C|\,|I|$。 [Lean 源码 · 两个有限基数相乘](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=268#L266)

### L271 Filling.besselDegree

全局 Bessel 度 $d_{\mathrm B}$ 是各无穷位的度 $d_v$ 的乘积。 [Lean 源码 · 度的乘积](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=271#L270)

### L273 Filling.besselDegree_pos

每个 Bessel 系统假设 $d_v>0$，有限乘积因此满足 $d_{\mathrm B}>0$。 [Lean 源码 · 将局部度的正性相乘](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=273#L273)

### L276 Filling.mainEnergy

令 $M_r$ 为秩 $r$ 的质量，主能量定义为 $D_c^2/(d_{\mathrm B}M_r)$。 [Lean 源码 · 主能量](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=276#L275)

### L280 Filling.unipOrder

置 $Q_{\mathcal U}=g^{fo(2k+2o+1)}$。局部化与幺幂逐层测度计算说明这是整幺幂子群约化像的阶。 [Lean 源码 · 幺幂阶的公式](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=280#L278) · [数学证明 · 局部幺幂质量的倒数](/proof/notes?file=src%2FNew%2FFilling%2FGlobalToLocal.lean#l249-isfillinglevelg_pow_mul_unipotentmass)

### L284 Filling.packetConst

令 $\overline{\mathcal S}$ 为 Bessel 子群的有限约化像。包常数为 $a_* = |\overline{\mathcal S}|\, Q_{\mathcal U}\,|\mathcal C|\,c_*$。 [Lean 源码 · 包常数的四个因子](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=284#L282)

### L289 Filling.besselEnergy

Bessel 能量为 $|\overline{\mathcal S}|D_c$。 [Lean 源码 · Bessel 能量](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=289#L286)

### L292 Filling.tailScale

尾部估计使用尺度 $\tau=b^{kf/4}$。 [Lean 源码 · 尾部尺度](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=292#L291)

### L296 Filling.codimFactor

余维项的因子为 $2\tau^2(b/g)^{kf}=2\tau^6/g^{kf}$，等式来自 $\tau^4=b^{kf}$。 [Lean 源码 · 余维因子](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=296#L294)

### L301 Filling.IsAdmissible

可容许性要求 $K_c$ 为 $K(g)$ 在 $U(X_0)(\mathbb A_f)$ 上的原像，且 $K\to G_q$ 满射。另外要求不同理想生成元、$\kappa_v$、$N$、坐标数以及整格层相对指数的界。余下四类定量条件分别限制频带与 Bessel 度的比较、主能量与 Bessel 能量的双边关系、余维因子、以及包常数与质量乘积所给的上界。 [Lean 源码 · 全部可容许性条件](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=318#L298) · [数学证明 · 所构造的数据满足这些条件](/proof/notes?file=src%2FNew%2FFilling%2FFillingAdmissible.lean#l40-填充数据满足-isadmissible)

## 换基项的计算与截断的存在

### L320 Filling.adelicToInf_apply

记 $d_{v,i}$ 为 $D_v$ 第 $i$ 个对角项。在 $D_v^{-1}\gamma_vD_v$ 中，左乘除以行尺度 $d_{v,i}$，右乘乘以列尺度 $d_{v,j}$。所以 $(i,j)$ 项为 $(\gamma_v)_{ij}d_{v,j}/d_{v,i}$。 [Lean 源码 · 对角矩阵的乘积公式](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=321#L320)

### L323 Filling.ratToInf_apply

有理点的第 $v$ 个分量的 $(i,j)$ 项是 $\Phi_v(\gamma_{ij})$。将它代入上一条，取得 $\Phi_v(\gamma_{ij})d_{v,j}/d_{v,i}$。 [Lean 源码 · 特化到对角嵌入的有理矩阵](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=324#L323)

### L326 Filling.coe_ratToFin

记 $\gamma_f$ 为把 $\gamma$ 的各项嵌入有限阿代尔后的标准基矩阵。有限位映射的定义就是先取 $\gamma_f$，再换基成 $L^{-1}\gamma_f L$。 [Lean 源码 · 展开有限位同态的定义](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=326#L326)

### L328 有理酉群可数

$E$ 在 $\mathbb Q$ 上有限维，故其底集可数。有限大小的矩阵集也是可数集。$G(E)$ 经取底层矩阵单射到这个集合，故可数。 [Lean 源码 · 酉矩阵的底层矩阵映射单射](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=328#L328)

### L332 Filling.finite_classUnip_inter_compact

取有限指标族 $j\mapsto i_j$ 和无穷位子矩阵空间中的紧集 $C$。对 $u\in\mathcal U_c(g)$，置 $A=Lh_c$，则有限位标准基矩阵可写成 $A k A^{-1}$，其中 $k=h_c^{-1}u_{\mathrm{fin}}h_c\in K(g)\subset \mathrm{GL}_r(\widehat{\mathcal O}_E)$。若其无穷位子矩阵 $x$ 在 $C$ 中，则有理数 $u_{i_j i_l}$ 在阿代尔中的像为

$$
\left(\left(x_{v,jl}\frac{d_{v,i_j}}{d_{v,i_l}}\right)_v,\ (A k A^{-1})_{i_j i_l}\right).
$$

[Lean 源码 · 由有限位同余条件与无穷位缩放恢复原矩阵项](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=339#L332)

对固定的 $j,l$，上式落在 $C\times\mathrm{GL}_r(\widehat{\mathcal O}_E)$ 的连续像中，因而落在某个紧集。$E$ 对角嵌入是阿代尔中的格，所以这个紧集里仅有有限多个可能的有理矩阵项。指标对有限，允许的元组以及由它们确定的无穷位子矩阵也有限。 [引用引理 · 有理点是阿代尔中的格](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean#l108-iscovolonelattice_ratadeles) · [引用引理 · 紧集的格前像有限](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean#l119-iscovolonelatticefinite_preimage) · [Lean 源码 · 对所有子矩阵项取有限乘积](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=339#L332)

### L343 Filling.exists_cutoff_classUnip

设 $H\le\mathcal U_c(g)$，$\Gamma$ 为其无穷位像。对上一条取全部矩阵指标。紧集在逐项取底层矩阵后仍紧，底层矩阵又能恢复酉群元素，因此 $\Gamma$ 与每个无穷位紧集的交有限。由无穷位群的局部紧 Hausdorff 性，每个 $\Gamma$ 中的点有紧邻域，可从中排除其余有限多个 $\Gamma$ 点，得到 $\Gamma$ 的离散性。 [Lean 源码 · 把紧集相交有限用于整个矩阵](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=349#L343)

离散子群的计数测度有可测截断 $\beta:G_\infty\to[0,\infty]$，满足 $\int_\Gamma\beta(uy)\,d\#(u)=1$。有理群到无穷位的映射单射，因为域嵌入单射且换基可逆。于是 $H\to\Gamma$ 双射，将积分写成计数和并沿此双射重编指标，得到对每个 $y$ 的等式 $\sum_{u\in H}\beta(u_\infty y)=1$。 [数学证明 · 离散子群的计数截断](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean#l82-hascutoff_count) · [Lean 源码 · 计数积分重编为有理子群上的和](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=352#L350)

[Lean 源码](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=352#L343)

### L356 Filling.classCutoff

先取 $\mathcal U_c^0(g)$ 的计数截断，再乘以为该类选取的盒分割函数，得到 $\beta_c$。定义用选择算子取盒分割函数，使用其分割性质时需证明有函数满足这些条件。 [Lean 源码 · 计数截断与盒分割的乘积](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=357#L354)

### L361 Filling.amplitude

将 Bessel 核乘以 $\beta_c(y)\beta_{c'}(\gamma_\infty^{-1}y)$ 的实值，再在无穷位群上积分，得到向量振幅 $A_{c,c'}(\gamma)$。 [Lean 源码 · Bochner 积分定义](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=362#L359)

### L366 Filling.amplitudeAbs

用 Bessel 核的扩展非负范数代替核，并以扩展非负实数积分，得到 $A_{c,c'}^{\mathrm{abs}}(\gamma)$。这使绝对可积性可表成该积分有限。 [Lean 源码 · 振幅的绝对积分](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=367#L364)

### L370 Filling.amplitudeSum

在 $T$ 中只对属于 $(c,s,c')$ 的项求和，得 $A_T(c,s,c')$。 [Lean 源码 · 局限于指定项集的级数](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=370#L369) · [数学证明 · 振幅的可和性](/proof/notes?file=src%2FNew%2FFilling%2FAmplitudeSums.lean#l110-summable_amplitude)

### L372 Filling.abs_kappa_eq

对 $\kappa_v=g\Phi_v(\varpi)/(2\pi i)$ 取复数范数。用 $g>0$、$\pi>0$ 与 $|i|=1$，得到 $|\kappa_v|=g|\Phi_v(\varpi)|/(2\pi)$。 [Lean 源码 · 取复数范数后化简](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=373#L372)

### L375 Filling.realFrameGram_ratToInf

规范化后的形式为 $J_1=D_v^*\Phi_v(J_N)D_v$，矩阵为 $\widetilde\gamma_v=D_v^{-1}\Phi_v(\gamma)D_v$。于是

$$
J_1\widetilde\gamma_v=D_v^*\Phi_v(J_N\gamma)D_v.
$$

取框架的行列项，且 $s_{v,a}$ 为实数，得 $Z_v(\widetilde\gamma_v)_{ab}=s_{v,a}s_{v,b}\Phi_v(Z(\gamma)_{ab})$。这里 $s_{v,a}s_{v,b}=\kappa_v^{o-a}\kappa_v^{o-b}/N$。 [Lean 源码 · 框架乘积在无穷位的换基](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=377#L375)

### L379 Filling.det_submatrix_realFrameGram_ratToInf

用同一个有限指标映射 $e$ 取行和列。上一条说明所得矩阵是 $D_e\Phi_v(Z(\gamma)[e,e])D_e$，其中 $D_e$ 的对角项为 $s_{v,e(a)}$。取行列式并将嵌入移出行列式，得到

$$
\det Z_v(\widetilde\gamma_v)[e,e]=
\left(\prod_a s_{v,e(a)}^2\right)\Phi_v\!\left(\det Z(\gamma)[e,e]\right).
$$

该计算对任意指标映射都成立，因为逐项的行列缩放公式不依赖于所选指标互异。 [Lean 源码 · 从行列式的置换展开提出缩放](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=382#L379)

### L384 Filling.unipCovolume_pos

$g,N,V_f,\Delta_E$ 都严格为正，所以 $\nu$ 定义中涉及它们的幂、乘积、除法和平方根均严格为正。由 $P>0$，再除以 $P$ 得 $\nu>0$。 [Lean 源码 · 共体积常数各因子为正](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=384#L384)

## 幺幂字符与项集

### L387 Filling.gIdele

$g$ 为非零有理整数，所以在 $E$ 中是单位。将这个单位映到有限阿代尔即得 $g$ 对应的有限伊代尔。 [Lean 源码 · 非零元素的单位像](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=387#L386)

### L391 Filling.unipotentChar

写 $\sigma(u)$ 为框架块中紧邻对角线上方的项之和。幺幂字符的值为 $\psi_f(-\sigma(u)/(g\varpi))$。 [Lean 源码 · 简单根坐标上的有限字符](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=391#L389)

### L395 Filling.Agrees

若对所有整幺幂元 $u,u'$，$\bar u\,s=s\,\bar u'$ 都蕴含二者的幺幂字符值相同，则称剩余矩阵 $s$ 满足 $\mathrm{Agrees}$。横线在这里表示有限位约化。 [Lean 源码 · 共轭连接下的字符相容性](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=396#L393)

### L400 Filling.IsStable

项集 $T$ 稳定的意思是，对任意 $u,u'\in\mathcal U(E)$，$\gamma\in T$ 等价于 $u^{-1}\gamma u'\in T$。 [Lean 源码 · 两侧幺幂作用下的稳定性](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=400#L398)

### L404 Filling.termsOfLink

指定链接子空间 $\Lambda$ 后，留下判别量 $\mathfrak g(\gamma)\ne0$ 且 $\operatorname{link}(\gamma)=\Lambda$ 的项。 [Lean 源码 · 指定链接的项集](/?file=src%2FNew%2FFilling%2FSetup.lean&view=source&end=404#L402) · [数学证明 · 大胞中的链接如何确定中间块](/proof/notes?file=src%2FNew%2FFilling%2FStableCells.lean#l96-fillinglink_big_cell_eq_iff)
