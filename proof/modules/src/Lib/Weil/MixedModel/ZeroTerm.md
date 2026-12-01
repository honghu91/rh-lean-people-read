# 从双曲分解到混合 Schrödinger 模型

设 $V=(J,X)$ 是带 Weil 数据的 CM 域上的空间，$\varepsilon=X^*JX$ 是标准阿代尔型。除注明有理坐标外，以下 $l,k,\iota$ 都使用标准阿代尔坐标，$l^\flat,k^\flat,\iota^\flat$ 表示相应坐标投影。 [分解与阿代尔坐标的定义](#l58-spacesplitting "从这组定义或引理的第一条中文小节开始")

适配坐标使用标准双曲标架，有限切片使用整盒的 Fourier 积分。 [数学证明 · 双曲标架的显式构造](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FHyperbolicSpace.lean#l23-hypspace) · [数学证明 · 平移整盒的 Fourier 积分](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean#l54-spacefourier_boxindicator)

混合系数的统一求和界来自紧盒覆盖重数。 [数学证明 · Wiener 型求和界](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean#l37-heisenbergisvacuumwiener_bound)

## 分解的坐标与抛物子群

### L32 G.mat_preserves_stdForm

酉群元 $g$ 的底层矩阵按定义满足 $g^*\varepsilon g=\varepsilon$。 [Lean 源码 · 取群元的保型条件](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source#L32)

### L35 stdForm_mul_stdForm_mul

在每个无穷位，标准型的对角项是 $\pm1$，在有限处为单位矩阵，故 $\varepsilon^2=1$。因此 $\varepsilon(\varepsilon A)=A$。 [Lean 源码 · 展开标准型的平方](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=36#L34)

### L38 G.mat_inv

从 $g^*\varepsilon g=\varepsilon$ 左乘 $\varepsilon$ 得 $(\varepsilon g^*\varepsilon)g=1$，所以 $g^{-1}=\varepsilon g^*\varepsilon$。 [Lean 源码 · 由保型式计算逆矩阵](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source#L38)

### L45 Space.ratMap_mulVec_vecAtPoint

设 $i$ 是从 $V_1$ 到 $V$ 的有理映射。在两侧标准坐标中，它的矩阵为 $X^{-1}iX_1$，$y$ 的坐标为 $X_1^{-1}y$。相乘消去 $X_1$，得到 $iy$ 的坐标 $X^{-1}iy$。 [Lean 源码 · 更换标架与矩阵作用交换](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=46#L45)

### L48 Space.gram_at_point_eq_map

取有理矩阵 $A,B$，将它们的列都换到标准坐标。由 $\varepsilon=X^*JX$，

$$
(X^{-1}A)^*\varepsilon(X^{-1}B)=A^*JB,
$$

右侧按逐项嵌入理解为阿代尔矩阵。 [Lean 源码 · 用标架的 Gram 条件消去逆矩阵](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=50#L48)

[Lean 源码](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=52#L48)

### L58 Space.Splitting

一个分解由两组有理全各向同性标架 $k,l$ 和余空间嵌入 $\iota$ 构成。要求 $l^*Jk=1$，$\iota^*J\iota=J_0$，且 $\iota$ 与两组标架都正交。再要求 $\dim V=\dim V_0+2p$，使这三个列块给出全空间的双曲分解。 [Lean 源码 · 定义分解的 Gram 等式和秩条件](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=66#L56)

### L70 hypSum

将秩为 $2p$ 的标准双曲空间与给定空间 $V_0$ 作正交直和，得到 $p$ 个双曲平面加上余空间 $V_0$ 的模型。 [Lean 源码 · 用标准双曲空间构造正交直和](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=70#L68)

### L77 splittingOfGram

给定矩阵 $M$，若 $M^*JM$ 是 $p$ 个双曲平面与 $V_0$ 的直和 Gram 矩阵，且总列数等于 $\dim V$，便把 $M$ 的前三个列块依序读作 $l,k,\iota$。选取 Gram 矩阵相应的块，逐项取得分解的定义等式。 [Lean 源码 · 从整块 Gram 恒等式提取三个标架的关系](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=79#L75)

### L85 Space.Splitting.kAdelic

将有理 $k$ 逐项嵌入阿代尔后左乘 $X^{-1}$，得标准坐标的 $k$ 标架。 [Lean 源码 · 用原空间的逆标架换坐标](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=85#L83)

### L89 Space.Splitting.lAdelic

将有理 $l$ 逐项嵌入阿代尔后左乘 $X^{-1}$，得标准坐标的对偶标架。 [Lean 源码 · 对 $l$ 作相同的坐标变换](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=89#L87)

### L93 Space.Splitting.iAdelic

余空间也有阿代尔标架 $X_0$，故嵌入在标准坐标下为 $X^{-1}\iota X_0$。 [Lean 源码 · 用两侧标架表示余空间嵌入](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=93#L91)

### L99 Space.Splitting.gram_kl

对 $l^*Jk=1$ 取共轭转置，因 $J=J^*$ 得 $k^*Jl=1$。 [Lean 源码 · 对双曲交叉块取共轭转置](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source#L99)

### L101 Space.Splitting.gram_ki

对 $\iota^*Jk=0$ 取共轭转置，得到 $k^*J\iota=0$。 [Lean 源码 · 反转余空间与 $k$ 的正交关系](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source#L101)

### L105 Space.Splitting.symm

交换 $l,k$，保持余空间嵌入。两组全各向同性条件及余空间的正交条件随之交换，交叉块仍是单位矩阵，因此得到对向分解。 [Lean 源码 · 交换双曲标架并保留余空间](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=105#L103)

### L107 Space.Splitting.gram_li

对向分解的 $k$ 就是原分解的 $l$。对它应用 $k^*J\iota=0$，得到 $l^*J\iota=0$。 [Lean 源码 · 将余空间正交公式用于对向分解](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source#L107)

### L115 Space.Splitting.kCoord

定义 $k^\flat=l^*\varepsilon$。双曲 Gram 条件说明，即使向量还有 $l$ 和余空间分量，此公式也恰好取出其 $k$ 坐标。 [Lean 源码 · 定义 $k$ 方向的坐标投影](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=115#L113)

### L119 Space.Splitting.iCoord

定义 $\iota^\flat=\varepsilon_0\iota^*\varepsilon$。其中 $\iota^*\varepsilon$ 与余空间配对得到 $\varepsilon_0$ 乘坐标，再乘 $\varepsilon_0$ 取回坐标本身。 [Lean 源码 · 用两侧标准型定义余空间坐标投影](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=119#L117)

### L123 Space.Splitting.lCoord

定义 $l^\flat=k^*\varepsilon$。与 $k$ 配对恰取出 $l$ 坐标。 [Lean 源码 · 定义 $l$ 方向的坐标投影](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=123#L121)

### L129 Space.Splitting.coord_mul_frame

把三个坐标投影分别乘上三个标架。对自身标架，$l^*\varepsilon k=k^*\varepsilon l=1$，而 $\varepsilon_0\iota^*\varepsilon\iota=\varepsilon_0^2=1$。其余六个积均为零，因为两组标架分别全各向同性，且都与余空间正交。 [Lean 源码 · 检查投影与标架组成的九个块](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=133#L126)

### L136 Space.Splitting.conjTranspose_coord

对投影定义取共轭转置，注意 $\varepsilon,\varepsilon_0$ 自共轭，得到 $(k^\flat)^*=\varepsilon l$、$(l^\flat)^*=\varepsilon k$ 与 $(\iota^\flat)^*=\varepsilon\iota\varepsilon_0$。 [Lean 源码 · 将共轭转置移入各因子](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=138#L135)

### L147 Space.Splitting.coord_mul_frame_mul

给投影和标架的九个关系再右乘任意矩阵。结合律说明，若矩阵先嵌进自身标架再投影，就恢复原矩阵，投影到其他方向则为零。最后三式直接将 $k^*\varepsilon,l^*\varepsilon,\iota^*\varepsilon$ 写为 $l^\flat,k^\flat,\varepsilon_0\iota^\flat$。 [Lean 源码 · 将标架关系用于任意列块](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=153#L144)

### L155 Space.Splitting.sum_frame_mul_coord_eq_one

将三个标架拼成方矩阵，将三个投影对应拼成行块。前一条投影关系给出行块矩阵是列块矩阵的左逆。方阵有左逆便有同一个右逆，因此

$$
kk^\flat+\iota\iota^\flat+ll^\flat=1 .
$$

[Lean 源码 · 由列数相等把左逆变为右逆](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=157#L155)

### L161 Space.Splitting.ActsOnFrame

$g$ 在 $k$ 标架上按矩阵 $a$ 作用的条件是 $gk=ka$。该式同时表达 $k$ 的列空间保持和作用矩阵。 [Lean 源码 · 定义固定全各向同性标架的条件](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=161#L159)

### L163 Space.Splitting.lCoord_mul_mat

若 $gk=ka$，则 $g^{-1}k=ka^{-1}$。用 $g^*\varepsilon g=\varepsilon$ 得 $(g^{-1}k)^*\varepsilon=k^*\varepsilon g$。两式合并给出 $l^\flat g=a^{-*}l^\flat$。 [Lean 源码 · 对保型关系和标架作用取共轭转置](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=164#L163)

### L166 Space.Splitting.ActsOnFrame.isUnit

从 $gk=ka$ 得 $g^{-1}ka=k$。左乘 $k^\flat$，得到 $(k^\flat g^{-1}k)a=1$。这是方阵的左逆关系，所以 $a$ 可逆。 [Lean 源码 · 用 $g^{-1}$ 和投影构造逆矩阵](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=167#L166)

### L173 Space.Splitting.levi

给定 $a\in\operatorname{GL}_p(\mathbb A_E)$ 和余空间酉元 $g_0$，定义 Levi 元

$$
kak^\flat+\iota g_0\iota^\flat+la^{-*}l^\flat.
$$

两个双曲方向的矩阵互为逆伴随，保持交叉配对，$g_0$ 保持余空间型，所以整体保型。各标架投影彼此消去交叉项，使矩阵乘法逐块进行，故得到群同态。 [Lean 源码 · 构造 Levi 矩阵并验证保型、乘法相容](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=176#L171)

### L182 Space.Splitting.levi_mul_lAdelic

将 Levi 的矩阵公式右乘 $l$。只有 $l^\flat$ 的项存留，得到 $l a^{-*}$。 [Lean 源码 · 计算 Levi 对 $l$ 的作用](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source#L182)

### L184 Space.Splitting.levi_mul_iAdelic

将 Levi 的矩阵公式右乘 $\iota$，只有 $\iota^\flat$ 的项存留，得到 $\iota g_0$。 [Lean 源码 · 计算 Levi 对余空间的作用](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source#L184)

### L188 Space.Splitting.levi_mul_kAdelic

将 Levi 的矩阵公式右乘 $k$，只有 $k^\flat$ 的项存留，得到 $ka$。 [Lean 源码 · 计算 Levi 对 $k$ 的作用](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=188#L186)

### L194 Space.Splitting.comp

若余空间 $V_0$ 还有分解 $(l',k',\iota')$，将其嵌进原空间。新的双曲标架分别为 $(l,\iota l')$ 和 $(k,\iota k')$，余空间嵌入为 $\iota\iota'$。第一组双曲平面与余空间正交，所以各 Gram 块由两个分解逐块合并。总秩关系也由两次分解的秩关系相加得到。 [Lean 源码 · 组合两个双曲分解的列块](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=196#L192)

### L198 Space.Splitting.gram_eq_hypSum

将有理标架拼成 $M=(l,k,\iota)$。逐块取两组双曲标架及余空间的 Gram 关系，得到 $M^*JM$ 正是 $p$ 个双曲平面与余空间的直和 Gram 矩阵。 [Lean 源码 · 将分解的 Gram 条件合成整矩阵等式](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=199#L198)

### L203 Space.Splitting.radicalElt

给定矩阵 $c,b$，记 $H=(b+b^*)/2$。幺幂元 $u(c,b)$ 在标架上的作用是

$$
k\mapsto k,\qquad
\iota\mapsto\iota+kc^*\varepsilon_0,\qquad
l\mapsto l-\iota c-k\left(j^{-1}H+\tfrac12c^*\varepsilon_0 c\right).
$$

将这些作用乘上各自投影便得到其矩阵。核对保型时，$l$ 像中新增的 $-\iota c$ 与 $\iota$ 像中新增的 $kc^*\varepsilon_0$ 在交叉配对中相消。在 $l$ 自配对中，两项 $-\tfrac12 c^*\varepsilon_0 c$ 消去余空间产生的 $c^*\varepsilon_0 c$，而 $j^{-1}H$ 反自共轭，故同其伴随相消。其他 Gram 块直接保持，所以该矩阵是酉元。 [Lean 源码 · 用投影写出幺幂作用并检查 Gram](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=206#L201)

### L208 Space.Splitting.continuous_radicalElt

$u(c,b)$ 的矩阵由矩阵加乘、共轭转置及固定标架组成，对 $(c,b)$ 连续，因此到酉群的映射连续。 [Lean 源码 · 逐项检查矩阵公式的连续性](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=209#L208)

### L213 Space.Splitting.radicalElt_mul_kAdelic

将幺幂矩阵右乘 $k$，除恒等项外，每项所含 $l^\flat$ 或 $\iota^\flat$ 都把 $k$ 送到零。因此 $u(c,b)k=k$。 [Lean 源码 · 幺幂元固定 $k$ 标架](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=213#L211)

### L217 Space.Splitting.radicalElt_mul_iAdelic

将幺幂矩阵右乘 $\iota$，有 $l^\flat\iota=0$、$\iota^\flat\iota=1$。故作用为 $\iota\mapsto\iota+kc^*\varepsilon_0$。 [Lean 源码 · 计算余空间嵌入增加的 $k$ 分量](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=218#L215)

### L220 Space.Splitting.radicalElt_mul

逐次作用于 $l,\iota,k$。在 $l$ 的像中，两步产生的余空间分量相加给出 $-\iota(c+c')$。沿 $k$ 的交叉改变量来自第二个幺幂元的 $-\iota c'$ 再经第一个作用，贡献 $-kc^*\varepsilon_0c'$。将它与 $(c+c')^*\varepsilon_0(c+c')/2$ 展开相比，反自共轭部分恰由 $b+b'+j c^*\varepsilon_0 c'$ 的对称化补上。因此

$$
u(c,b)u(c',b')=u(c+c',\,b+b'+j c^*\varepsilon_0c').
$$

[Lean 源码 · 展开三块上的乘法并合并交叉项](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=222#L220)

### L224 Space.Splitting.radicalElt_inv

在乘法公式取 $(c',b')=(-c,-b)$，剩下的中心参数为 $-j c^*\varepsilon_0c$，反自共轭。幺幂公式只用该参数的自共轭部分，因此乘积为单位元，得到 $u(c,b)^{-1}=u(-c,-b)$。 [Lean 源码 · 用反自共轭交叉项验证逆元](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=225#L224)

### L227 Space.Splitting.levi_conj_radicalElt

以 $\operatorname{levi}(a,g_0)$ 共轭。其逆在 $l$ 上为 $a^*$，正向在余空间上为 $g_0$，故从 $l$ 到余空间的参数变为 $g_0c a^*$。从 $l$ 到 $k$ 的矩阵被左右乘 $a,a^*$。由于 $g_0^*\varepsilon_0g_0=\varepsilon_0$，平方项也按同一方式变换，中心参数成为 $a b a^*$。 [Lean 源码 · 用三个标架上的 Levi 作用计算共轭](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=228#L227)

### L230 Space.Splitting.exists_levi_mul_radicalElt_eq

取 $a=2I$ 和 $b'=b/3$。由共轭公式，$\operatorname{levi}(a,1)$ 把 $u(c,b')$ 共轭为 $u(2c,4b/3)$。由幺幂乘法，$u(c,b')u(c,b)$ 具有同样参数，差一个反自共轭的 $j c^*\varepsilon_0c$，在幺幂矩阵中消失。于是在共轭等式右乘 Levi 元，得要求的交换关系。 [Lean 源码 · 代入 $2I$ 与 $b/3$ 并核对交换关系](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=233#L230)

### L235 Space.Splitting.radicalElt_zero_mul

在幺幂乘法公式的第一个参数取 $c=0$，交叉项消失，故 $u(0,b)u(c',b')=u(c',b+b')$。 [Lean 源码 · 将混合交叉项取零](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=236#L235)

### L240 Space.Splitting.exists_eq_radicalElt_mul_levi

设 $gk=ka$。由于 $a$ 可逆，且 $l^\flat g=a^{-*}l^\flat$，$g$ 在 $(l,\iota,k)$ 的坐标矩阵有下三角块形式，对角为 $(a^{-*},g_0,a)$。对 $g\iota$ 取 Gram 矩阵可知余空间块 $g_0$ 保型。右乘 $\operatorname{levi}(a,g_0)^{-1}$ 后得到对角为恒等的幺幂矩阵。将其从 $l$ 到余空间的块写成 $-c$，从 $l$ 到 $k$ 的块写成 $q$。再对这个矩阵的 $l,\iota$ 取 Gram，得到从余空间到 $k$ 的块为 $c^*\varepsilon_0$，并且 $q+q^*=-c^*\varepsilon_0c$。

取 $b=-jq$，就有

$$
q=-\tfrac12\left(j^{-1}(b+b^*)+c^*\varepsilon_0c\right).
$$

于是该幺幂矩阵正是 $u(c,b)$。乘回 Levi 元得到分解，同时 $g_0=\iota^\flat g\iota$。 [Lean 源码 · 从各标架上的保型关系求幺幂参数与余空间块](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=249#L238)

## 适配标架与 Heisenberg 作用

### L253 Space.Splitting.IsMixedLaw

连续线性算子族 $T_x$ 满足混合模型作用律，指对 $y=la+\iota w+kb$ 有

$$
T_x\varrho(y)f=\beta_+(2x+a,b)\,\varrho_0(w)\,T_{x+a}f ,
$$

其中 $\beta_+$ 为双曲坐标上用到的标准 Heisenberg 字符。$l$ 分量平移参数，$k$ 分量给出相位，余空间分量施加 Heisenberg 作用。 [Lean 源码 · 按三个投影定义混合模型作用律](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=254#L251)

### L259 Space.Splitting.frameAt

给定酉元 $g$ 与可逆矩阵 $t$，拼接 $lt^{-*},kt,\iota$，再左乘 $g^{-1}$。这个矩阵在后面的实积分与有限切片中用来换到适配坐标。 [Lean 源码 · 定义含尺度 $t$ 的换标架矩阵](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=259#L258)

### L262 Space.Splitting.gram_frameAt

左乘 $g^{-1}$ 保持 Gram。将 $l,k$ 分别右乘 $t^{-*},t$ 后，非零交叉块成为 $t^{-1}t=1$，两个自配对仍为零。余空间块和各正交关系保持，所以 Gram 是双曲型和 $\varepsilon_0$ 的正交直和。 [Lean 源码 · 在新标架中计算完整分块 Gram](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=263#L261)

### L267 Space.Splitting.IsAdapted

称 $g$ 对 $t$ 适配，若 $g^{-1}(lt^{-*},kt,\iota)$ 在各无穷位具有标准 Euclidean 正交归一列，并且有限处矩阵项均整。 [Lean 源码 · 对换标架矩阵施加正交与整性条件](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=267#L265)

### L272 Space.Splitting.exists_isAdapted_and_frame_eq

先取 $M=(lt^{-*},kt,\iota)(X_{\rm hyp}\oplus1)$，其中 $X_{\rm hyp}$ 把双曲 Gram 矩阵化为标准正负型。前一条给出 $M^*\varepsilon M$ 为双曲正负型与 $\varepsilon_0$ 的直和标准型。在任一无穷位用 Sylvester 惯性定律比较两套符号，得到保持符号的列重排。以该重排把 $M$ 变成标准酉元 $g$，于是 $M$ 等于 $g$ 按对应指标重排后的矩阵。

将这式左乘 $g^{-1}$，可见适配矩阵是把 $X_{\rm hyp}^{-1}\oplus1$ 作相应的指标重排。标准双曲标架的逆在无穷位正交、有限处整，重排保持两性质。因此所构造的 $g$ 对所给 $t$ 适配。 [引用引理 · 双曲标架及其逆的正交整性](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FHyperbolicSpace.lean#l34-isorthointegral "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 匹配正负号并构造适配酉元](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=288#L269)

### L293 Space.Splitting.levi_mem_Γ

若 $a$ 为有理可逆矩阵，$g_0$ 来自余空间的有理群，便在有理分裂坐标中令两双曲方向的作用分别为 $a,a^{-*}$，余空间作用取 $g_0$ 的有理代表。此矩阵有理且保型。搬到阿代尔标架，恰给出 Levi 的三个块，因此所得 Levi 元属于 $\Gamma$。 [Lean 源码 · 将 Levi 的三个块还原为有理坐标](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=295#L292)

### L301 Space.Splitting.radicalElt_mem_Gamma

设 $c$ 为有理矩阵，$b$ 是有理矩阵的阿代尔像，且幺幂公式中的余空间参数为 $X_0^{-1}c$。将幺幂矩阵搬回有理坐标，$\varepsilon_0=X_0^*J_0X_0$ 使所有 $X_0$ 消去。所得各块只由有理 $c,b$、有理标架和 $J_0$ 构成。它保型，故原阿代尔矩阵是有理酉元的像。 [Lean 源码 · 用余空间 Gram 关系消去阿代尔标架](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=305#L298)

### L308 Space.Splitting.kAdelic_mulVec_mem_ratVectors

对有理参数 $b$，乘阿代尔标架 $k_{\mathbb A}=X^{-1}k_{\rm rat}$ 的结果等于 $X^{-1}(k_{\rm rat}b)$。这是有理向量 $k_{\rm rat}b$ 的标准坐标。 [Lean 源码 · 给出像向量的有理代表](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=309#L307)

### L328 Space.Splitting.realMatrix

取阿代尔矩阵的各无穷分量，按无穷位排列成复块对角矩阵，再重排索引以配合实向量的坐标顺序。 [Lean 源码 · 按无穷位形成块对角矩阵](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=329#L326)

### L331 Space.Splitting.realVec_realCoordSum

实坐标的直和换元将两个向量按指标拼接。嵌入阿代尔后，每个索引仍来自原来同一个直和分量，有限部分都为零，故等于分别嵌入再取直和。 [Lean 源码 · 核对直和换元的各个实坐标](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=332#L331)

### L338 Space.Splitting.realVec_realMatrix_mulVec

每个无穷位的块只作用于同一位的向量坐标。故先以实块矩阵作用再嵌入，得到与阿代尔矩阵乘实向量嵌入相同的无穷分量，有限分量均为零。 [Lean 源码 · 按无穷位展开矩阵乘法](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=339#L337)

### L342 Space.Splitting.realMatrix_orthonormal

若 $A$ 适配，则其每个无穷位矩阵 $A_v$ 满足 $A_v^*A_v=1$。整体实块矩阵的 Gram 因而按位是单位矩阵，重排后仍为单位矩阵。 [Lean 源码 · 逐位使用正交归一条件](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=343#L341)

### L347 Space.Splitting.beta_eq_coords

写 $y=la+\iota w+kb$、$y'=la'+\iota w'+kb'$。配对中同侧双曲项和与余空间混合的项都为零。剩下 $b$ 与 $a'$、$a$ 与 $b'$ 的两个单位交叉配对，以及 $w,w'$ 的余空间配对。由于加性字符将求和变为乘积，

$$
\beta_V(y,y')=\beta_+(b,a')\beta_+(a,b')\beta_0(w,w') .
$$

[Lean 源码 · 用三个投影分解 Heisenberg 字符](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=351#L345)

### L353 Space.Splitting.isMixedLaw_comp_rho

设算子 $Z$ 在 $k$ 平移下不变，且把 $\iota$ 平移变成余空间平移。令 $T_x=Z\varrho(lx)$。将参数 $y$ 拆成 $la+\iota w+kb$，再用 Heisenberg 乘法把 $\varrho(kb)$ 移到 $Z$ 旁并消去，把 $\varrho(\iota w)$ 穿过 $Z$。剩下 $l(x+a)$，字符由刚得到的分块配对合并为 $\beta_+(2x+a,b)$。故这族算子满足混合模型作用律。 [Lean 源码 · 移动并消去 $k$ 平移，再合并字符](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=357#L353)

### L364 Space.Splitting.IsAdapted.omega_projReal_of_isMixedLaw

设 $g$ 对 $t$ 适配，$T$ 满足混合模型作用律。记 $P^\infty$ 为原空间的实真空投影、$P^\infty_0$ 为余空间的投影，令 $N_x f=T_{t^{-*}\operatorname{realVec}(x)}(\omega(g)f)$。展开 $P^\infty f$，它是以 $e^{-\|y\|^2/2}$ 加权的实 Heisenberg 平移积分。利用 $g^{-1}(lt^{-*},kt,\iota)$ 的实正交性，将积分变量换成双曲坐标 $(a,b)$ 和余空间坐标 $w$。换元保测且保持 Gaussian。用混合模型作用律，$w$ 的积分成为 $P^\infty_0$，$a$ 平移混合参数，$b$ 只进入字符。

固定 $x$，在 $a$ 积分中将 $x+a$ 换为 $a$。对 $b$ 的 Gaussian 乘字符积分，应用 $A=I/2$ 的复 Gaussian 恒等式。写 $q=p\,\#\{v\mid\infty\}$，合并两个双曲变量的 Gaussian 后得

$$
N_x P^\infty f
=e^{-\|x\|^2}\int_{\mathbb C^q}
2^q e^{-\|a\|^2}P^\infty_0N_a f\,d\mu_{\mathrm{real}}(a).
$$

原投影核可积，且 Heisenberg 作用有统一算子界，保证几次换元与积分交换成立。在同一等式取 $x=0$ 并在余空间投影，认出积分是 $P^\infty_0N_0P^\infty f$。因此实真空在混合模型中给出所需的 Gaussian。 [引用定义 · 实真空投影的积分](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l149-spaceprojreal) · [引用引理 · 复 Gaussian 积分](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean#l54-integral_gauss) · [Lean 源码 · 正交换元后分离三组变量并计算 Gaussian](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=389#L361)

[Lean 源码](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=391#L364)

### L395 Space.Splitting.IsAdapted.exists_real_zeroTerm

要把 $T_0\omega(g)$ 作用到实向量积分 $v\otimes f$ 上，先考虑实真空的 Heisenberg 平移 $v_y=\varrho^\infty(y)v_{\rm vac}$。由实积分的平移公式，$v_y\otimes f$ 是 $P^\infty f$ 的对应 Heisenberg 平移。用 $\omega(g)$ 将这个位移搬到 $gy$。取 $gy$ 在三个适配标架上的坐标，混合模型作用律使余空间坐标施加余空间平移，双曲坐标给字符与混合参数。上一条把该参数处的实真空系数变成 $\exp(-\|a_y\|^2)$ 乘零处系数。

于是将 $y$ 映到余空间中相应的实真空平移，乘上述 Gaussian 与字符，得到连续有界的核。这核对每个 $y$ 给出 $v_y$ 所应对应的像。真空平移的积分提升引理把它延拓为有界线性算子 $L$，其像在余空间实 Fock 空间内。因此对任意 $v,f$，

$$
T_0\omega(g)(v\otimes f)
=(Lv)\otimes\bigl(T_0\omega(g)P^\infty f\bigr).
$$

[引用引理 · 由真空平移核构造有界线性算子](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l220-heisenbergisvacuumexists_lift) · [Lean 源码 · 在有界 Gaussian 核上应用提升引理](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=405#L392)

## 有限切片与适配真空

### L421 Space.Splitting.finFrameVector

用适配标架的有限分量把三个参数 $(a,b,w)$ 合成有限阿代尔向量，公式为 $g_f^{-1}(l_ft_f^{-*}a+\iota_f w+k_ft_f b)$。 [Lean 源码 · 合成三个有限坐标参数](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=421#L419)

### L425 Space.Splitting.sliceDatum

给定有限测试函数 $\Psi$ 和混合参数 $x$，固定余空间参数 $y$。把 $\Psi$ 在适配有限向量 $(x,b,y)$ 处的值乘字符 $\psi_0(x^*1_S b)$，再对 $b$ 在 $S$ 以外整的区域积分。$S$ 上的对偶变量经字符做部分 Fourier 变换，所余函数依赖 $y$。 [Lean 源码 · 定义有限变量的部分 Fourier 切片](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=426#L423)

### L437 Space.Splitting.smul_finFrameVector

标架乘向量是有限阿代尔线性运算，将三个参数同时乘 $c$，等于把合成后的向量乘 $c$。 [Lean 源码 · 将标量移过列块矩阵](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=438#L436)

### L441 Space.Splitting.adjoint_mulVec_finFrameVector

有限处标准型是单位矩阵，适配标架 $F$ 的 $F^*F$ 为两个双曲方向互换、余空间恒等的矩阵。故对 $F(a,b,w)$ 左乘 $F^*$，得到 $(b,a,w)$。 [Lean 源码 · 取标架 Gram 公式的有限分量](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=443#L440)

### L446 Space.Splitting.exists_eq_finFrameVector

上一式给出了合成标架矩阵的左逆，即先乘其伴随再交换两个双曲坐标。总列数等于原空间秩，因此该矩阵也有右逆。于是任意有限向量都可以用三个参数表示。 [Lean 源码 · 从有限标架的左逆得到满射](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=449#L445)

### L452 Space.Splitting.star_dot_finFrameVector

将两个向量都写成 $F$ 作用后的形式。把一个 $F$ 移到配对另一侧成为 $F^*$，得中间的 $F^*F$。它交换双曲坐标，故结果为 $a^*b'+b^*a'+w^*w'$。 [Lean 源码 · 用伴随公式将内积改写到三个分量](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=454#L451)

### L461 Space.Splitting.IsAdapted.finFrameVector_mem_integralBox

适配性给出有限矩阵 $F$ 的项都整，所以在指定 $S$ 上三个坐标均整时，合成向量也整。反过来，伴随 $F^*$ 仍整，乘它并交换两个双曲坐标，就取回三个原参数。因此合成向量在 $S$ 上整恰好等价于三个坐标都在 $S$ 上整。 [Lean 源码 · 对标架和显式逆都应用整性保持](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=465#L460)

### L470 Space.Splitting.IsMixedLaw.apply_omega_rho_finFrameVector

把适配有限向量的 Heisenberg 作用移过 $\omega(g)$。此时其位移在原分裂中的三个坐标是 $t^{-*}a,tb,w$。将它们代入混合模型作用律，双曲配对中的 $t^{-1}t$ 相消。有限加性字符于是为 $\psi_0(\tfrac12 b^*(2x+a))$，余空间 Heisenberg 位移为 $w$，混合参数从 $t^{-*}x$ 变成 $t^{-*}(x+a)$，其中各有限向量按源码的有限坐标嵌入解释。 [Lean 源码 · 将有限适配位移送入混合作用律](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=475#L469)

### L479 Space.Splitting.IsAdapted.omega_projOn_of_isMixedLaw

记 $P^S$ 为 $S\cup\bar S$ 上的有限真空投影，$x'$ 为 $x$ 在这些位置以外的分量。$P^S f$ 在这些位置的整 Heisenberg 平移下不变。若 $x$ 在其中某处不整，由标准格对字符配对的自对偶性，可取支撑于这些位置的整 $b$，使 $\psi_0(b^*x)\ne1$。作仅含 $b$ 坐标的有限适配平移，投影后的原数据保持不变，但混合系数按上一条乘以该非平凡字符，所以它必为零。

若 $x$ 在 $S\cup\bar S$ 上整，取 $a$ 为这一部分的负值，用整适配平移将混合参数变为 $x'$。将任意支撑于这些位置的整余空间位移 $w$ 与之组合，再用混合模型作用律，可见从 $x$ 得到的是 $x'$ 处系数的余空间真空投影。合并两种情形，

$$
T_{t^{-*}\operatorname{finVec}(x)}(\omega(g)P^S f)
=1_{\rm int}(x)\,
P^S_0 T_{t^{-*}\operatorname{finVec}(x')}(\omega(g)P^S f).
$$

[引用引理 · 有限标准格的字符自对偶性](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean#l62-stdlatticemem_stdlattice_iff_psi%E2%82%80) · [Lean 源码 · 用整平移检查非整处消失及整处只剩投影](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=489#L477)

### L491 Space.Splitting.IsAdapted.exists_omega_vacElem_of_isMixedLaw

将 $t^*x$ 拆成实分量和有限分量。对真空使用无穷真空投影公式，取出实分量的 Gaussian。再在有限投影公式中取全部有限位，取出有限整部指示函数，并把余下的有限混合参数变为零。两种计算相容，因为实投影与有限 Heisenberg 作用交换，适配位移由混合模型作用律搬运。最后的余空间向量在各部分均为真空，故是 $c\,v_0$。合并 Gaussian 与指示函数，得到

$$
T_x(\omega(g)v)=c\,|e(t^*x)|^2 v_0 ,
$$

其中 $e$ 为阿代尔真空函数。 [Lean 源码 · 联合实与有限投影并识别阿代尔真空系数](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=499#L491)

### L504 Space.Splitting.IsAdapted.omega_name_of_isMixedLaw

设 $S\cap\bar S=\varnothing$，$\Psi$ 是只读 $S$ 的 Schwartz–Bruhat 函数。用有限 Schrödinger 作用，把 $\Psi$ 写成标准整盒指标的有限个 Heisenberg 平移的线性组合。局部数据替换与切片积分都线性，所以只需处理一个平移。将产生该平移的向量分解为有限适配坐标 $(a,b,w)$。混合模型作用律先给出余空间平移、混合参数 $x+a$ 和字符 $\psi_0(b^*(2x+a)/2)$。有限投影再要求 $x+a$ 在 $S\cup\bar S$ 上整。 [引用引理 · 有限测试函数的 Heisenberg 展开](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean#l218-spaceexists_schrodingercomb_eq) · [Lean 源码 · 归约到一个平移并改用适配坐标](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=514#L501)

对该平移计算切片，变量的有限整性可按标架的三个坐标分别检验。在 $b$ 方向先移去指标函数的平移，把积分换成单位盒上的字符积分。字符在整格上平凡时该积分为 $1$，否则为零。所得整性条件正是 $x+a$ 在 $S\cup\bar S$ 上整，外乘字符与混合模型计算一致。因此余空间在 $S$ 的局部函数恰是 $\Psi_x$，由定义的部分 Fourier 切片给出。其余有限位的数据来自 $P^S f$ 在 $x$ 的外部部分 $x'$ 处的混合系数。对有限线性组合求和，得到

$$
T_{t^{-*}\operatorname{finVec}(x)}\omega(g)(\Psi\otimes f)
=\Psi_x\otimes T_{t^{-*}\operatorname{finVec}(x')}\omega(g)P^S f.
$$

[引用引理 · 平移整盒的 Fourier 积分](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean#l54-spacefourier_boxindicator) · [Lean 源码 · 比较整性指标与字符，识别切片](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=520#L512)

[Lean 源码](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=520#L504)

## 商平均、绝对收敛及 theta 展开

### L531 Space.Splitting.isContPeriodic_along_k

固定余空间参数 $y$，函数 $b\mapsto f(\iota y+kb)$ 连续。若 $\xi$ 是有理参数，$k\xi$ 是原空间的有理位移。由于 $k$ 全各向同性且与 $\iota$ 正交，$k\xi$ 与 $\iota y+kb$ 的 Heisenberg 字符为 $1$。theta 泛函在有理 Heisenberg 平移下不变，故改用 $b+\xi$ 仍得相同值。这给出沿 $k$ 的加法商上的连续周期函数。 [Lean 源码 · 用正交性消掉字符，再用有理位移不变性](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=533#L531)

### L535 Space.Splitting.exists_zeroTerm

要构造一个落在余空间 Weil 数据空间的有界算子，且其坐标值为

$$
(Zf)(y)=\operatorname{mean}_{b\in\mathbb A_E^p/E^p} f(\iota y+kb).
$$

先取尺度为 $1$ 的适配酉元 $g$，把双曲模型和余空间的直和标准坐标搬到原分解。令 $\lambda(F)$ 为 $\omega(g)F$ 沿 $k$ 在余空间坐标零处的平均。前一条保证商积分存在。因为坐标求值是连续 theta 泛函复合保范平移，且商测度为概率，$\lambda$ 是连续线性泛函。 [数学证明 · 加法商的概率归一化](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean#l38-iscovolonelattice) · [Lean 源码 · 用适配酉元和商平均定义泛函](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=540#L535)

固定双曲模型数据 $u$，对 $v$ 考察 $\lambda(u\boxtimes v)$。余空间的有理 Heisenberg 平移经 $g$ 后是原空间的有理位移，且与 $k$ 正交。因此这个关于 $v$ 的泛函具有余空间 theta 的有理不变性。由唯一性，它等于 $c(u)\theta_0(v)$。可用任取一个 theta 非零的数据求得 $c(u)$，故 $c$ 是有界线性泛函。

对直和真空的 Heisenberg 平移，两方向的平移在数据直积中分别作用。以 $c$ 作用于双曲因子，并保留余空间的真空平移，便给出这些平移在余空间的像。这个取值核连续有界。积分提升引理将其延拓为有界线性映射。对任意余空间坐标 $y$，将其求值泛函复合此映射。由真空平移上的恒等式，它与 $\lambda$ 先施加相应余空间位移所得的泛函一致。逆用 $\omega(g)$ 回到原分解，位移变成 $\iota y$，与 $kb$ 的作用无额外字符，求值即所要的平均。 [引用引理 · 由真空位移构造有界提升](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l220-heisenbergisvacuumexists_lift) · [引用引理 · 真空及其平移和数据直积相容](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean#l85-spacerho_boxprod "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 用 theta 唯一性识别像的坐标值](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=552#L541)

[Lean 源码](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=552#L535)

### L556 Space.Splitting.zeroTerm

从上一条选取连续线性算子 $Z$，使其每个坐标值等于指定的加法商平均。这就是分裂的零项算子。 [Lean 源码 · 从存在性引理选出零项算子](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=556#L554)

### L560 Space.Splitting.zeroTerm_apply

$Z$ 由带有坐标等式的存在性引理选出。应用该等式，在余空间参数 $y$ 的值就是 $b\mapsto f(\iota y+kb)$ 的加法商平均。 [Lean 源码 · 取定义时保留的逐坐标平均式](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=561#L558)

### L563 Space.Splitting.zeroTerm_rho_kAdelic

先平移 $kx$ 再取零项。因为 $k$ 方向的自配对和同 $\iota$ 的配对都为零，平移只把被平均的 $b$ 换成 $b+x$。商 Haar 平均平移不变，所以零项不变。 [Lean 源码 · 沿 $k$ 的位移变成商积分换元](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=565#L563)

### L567 Space.Splitting.zeroTerm_rho_iAdelic

在 $\iota$ 方向平移不会改变 $b$，因为它与 $k$ 正交。参数 $y$ 变成 $y+x$，而剩余的字符是余空间配对 $\beta_0(y,x)$。这正是余空间的 Heisenberg 作用，所以 $\iota$ 平移穿过零项后成为 $\varrho_0(x)$。 [Lean 源码 · 从商平均中提出余空间字符](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=568#L567)

### L571 Space.Splitting.mixedTerm

对 $x\in\mathbb A_E^p$，先施加 $\varrho(lx)$，再取零项，定义 $f[x]=Z\varrho(lx)f$。这是原数据到余空间数据的有界线性算子。 [Lean 源码 · 平移与零项的复合](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=571#L570)

### L573 Space.Splitting.mixedTerm_zero

在 $x=0$ 时，$\varrho(lx)$ 是恒等，因此 $f[0]=Zf$。 [Lean 源码 · 消去零位移](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source#L573)

### L577 Space.Splitting.isMixedLaw_mixedTerm

已证 $Z$ 在 $k$ 位移下不变，且将 $\iota$ 位移降为 $\varrho_0$。对这两个性质使用混合模型作用律的构造引理，得到 $x\mapsto Z\varrho(lx)$ 满足该作用律。 [Lean 源码 · 从两种零项平移性质推出混合作用公式](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=578#L575)

### L583 Space.Splitting.exists_tsum_mixedTerm_le

取尺度为 $1$ 的适配真空 $u=\omega(g)v$。由 Weil 作用的真空归一化，$u(0)\ne0$。适配真空公式给出 $u[x]$ 是 $|e(x)|^2$ 乘一个固定余空间向量。阿代尔真空函数平方可积，故 $x\mapsto u[x]$ 可积。对任意位移 $z$，混合模型作用律说明 $\|Z\varrho(z+lx)u\|=\|u[l^\flat z+x]\|$，因为额外字符与余空间平移不改变范数。 [引用引理 · Weil 作用后的真空在原点非零](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean#l81-heisenbergisvacuumconj_delta_mul_weilrep_vacelem)

这正满足 Wiener 型求和界的条件，取其中的有界算子为 $Z$、方向映射为 $x\mapsto lx$。得到紧集 $B$ 与常数 $M$，使任意加法映射 $\phi$ 下

$$
\sum_\xi \|f[\phi(\xi)]\|\le \#\phi^{-1}(B)\,M\|f\|.
$$

[引用引理 · Wiener 型求和界](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean#l37-heisenbergisvacuumwiener_bound) · [Lean 源码 · 用适配真空的可积系数验证求和界的前提](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=590#L580)

### L592 Space.Splitting.tsum_enorm_mixedTerm_le

将上条的 $\phi$ 取为有理参数的对角嵌入。它在紧集 $B$ 中只有有限个点，故可把点数吸收到常数 $M$ 中，得到 $\sum_{\xi\in E^p}\|f[\xi]\|\le M\|f\|$。 [数学证明 · 有理格与紧集的有限交](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean#l119-iscovolonelatticefinite_preimage) · [Lean 源码 · 把固定有限点数吸收进常数](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=594#L592)

### L596 Space.Splitting.summable_norm_mixedTerm

上条的扩展非负实数范数和有有限上界。各项为普通非负范数，故转成实数后仍有有限和，即该范数族可和。 [Lean 源码 · 从有限扩展非负和推出实数可和](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=597#L596)

### L604 Space.Splitting.hasSum_theta_mixedTerm

对沿 $k$ 的连续周期函数 $F(b)=f(kb)$ 做 Fourier 反演。取源码使用的对偶族 $\chi_\xi(b)=\beta_+(b,\xi)^2$，其中 $\xi\in E^p$。要识别 Fourier 系数，将有理 Heisenberg 位移 $l\xi$ 加到 $f(kb)$。theta 的有理不变性使沿 $l\xi$ 平移可以从求值中移去，移动次序时产生的字符为 $\beta_+(\xi,b)^{-2}=\chi_\xi(b)$。因而取 $Z\varrho(l\xi)f$ 在余空间零处的值，正好是 $\chi_\xi F$ 的商平均，即 Fourier 系数 $\theta_0(f[\xi])$。

这些系数的模长之和有限，因为 $\theta_0$ 有界，且 $\sum_\xi\|f[\xi]\|<\infty$。在 $b=0$ 应用 Fourier 反演，所有对偶字符的值都是 $1$，因此

$$
\theta_V(f)=F(0)=\sum_{\xi\in E^p}\theta_0(f[\xi]).
$$

[数学证明 · 对偶字符族的 Fourier 反演](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean#l66-isdualfamilyfourier_inversion) · [Lean 源码 · 识别 Fourier 系数并在零点反演](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=611#L599)

### L615 Space.Splitting.IsAdapted.mixedTerm_omega_vacElem

一般适配真空公式给出 $(\omega(g)v)[x]=c\,|e(t^*x)|^2 v_0$。若 $c=0$，所有混合系数都为零。对 $\omega(g)v$ 的任意 Heisenberg 平移，混合模型作用律把其系数表示为原系数的平移、余空间作用和字符，因此也全为零。由 theta 展开可知每个这样的平移的 theta 值都为零，也就是 $\omega(g)v$ 的所有坐标求值为零。数据空间的求值分离向量，而 $\omega(g)$ 保持真空的非零内积范数，矛盾。故 $c\ne0$。 [Lean 源码 · 用 theta 展开和真空的单位内积排除零系数](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=619#L613)
