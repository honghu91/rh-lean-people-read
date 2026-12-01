# 阿代尔酉群的格点积分、商测度与 Petersson 内积

### L23 派生实例 L23

$G=G_\infty\times G_f$ 的两部分都使用 Borel 可测结构，并具有可数拓扑基。群乘法和取逆连续，故 Borel 可测。这里 $G\times G$ 的 Borel 结构就是乘积可测结构，所以联合乘法给出 `MeasurableMul₂`，取逆给出 `MeasurableInv`。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source#L23)

### L33 乘积 Haar 测度

无穷部分取紧对偶归一化的 Haar 测度，有限部分取标准紧开子群体积为 $1$ 的 Haar 测度。两者的乘积在整个阿代尔酉群上仍为 Haar 测度。 [Lean 源码 · 在直积群上取乘积 Haar 测度](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=33#L30)

### L35 群测度的可数有限分解

阿代尔群的 Haar 测度可以写成可数个有限测度的和。群有可数紧覆盖，可用逐次从紧集中扣除先前部分的办法将覆盖分成可测片，每片测度有限。 [Lean 源码 · 从已有群测度实例导出可数有限性](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source#L35)

### L40 Space.quotMeasure

给有理子群 $\Gamma$ 计数测度，对其左作用选取可测截断函数。用截断函数加权群的 Haar 测度，即可在群上计算左 $\Gamma$ 不变函数在 $\Gamma\backslash G$ 的积分。这个加权测度在源码中记为 $\texttt{V.quotMeasure}$。 [Lean 源码 · 以截断权重定义商积分测度](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=40#L37)

### L48 encard_hermitian_le

给定阿代尔矩阵的紧集 $B$。设 $\mathcal H_x$ 是有理 Hermitian 矩阵 $H$ 的集合，要求每项乘 $2_\infty^{-(x_i+x_j)}$ 后整个矩阵落在 $B$。取 $\vartheta\in E$ 使 $\vartheta-\bar\vartheta\ne0$。映射

$$
\mathcal H_x\times\mathcal H_x\longrightarrow\operatorname{Mat}_n(E),\qquad
(H,H')\longmapsto H+\vartheta H'
$$

是单射。若两个像相等，再取共轭转置并相减，就得到 $(\vartheta-\bar\vartheta)(H'_1-H'_2)=0$，继而两分量分别相等。对像逐项作同样伸缩，结果落在紧集 $B+\vartheta B$。对全部有理矩阵应用伸缩盒计数，得到

$$
|\mathcal H_x|^2\le C_0\,2^{2d\sum_{i,j}(x_i+x_j)_+},
\qquad d=\#\{v\mid\infty\}.
$$

右端有限，所以可开平方，得到所需上界 $C_0^{1/2}2^{d\sum_{ij}(x_i+x_j)_+}$。 [数学证明 · 伸缩盒中的有理点计数](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean#l201-encard_le_of_dyadic_box) · [Lean 源码 · 把两个 Hermitian 矩阵注入一个任意矩阵后开平方](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=59#L45)

### L63 Space.ideleAbs_det_x

设 $X$ 是把有理 Hermitian 矩阵 $J$ 化为标准阿代尔 Gram 矩阵的标架。对 $X^*JX=J_{\rm std}$ 取行列式的阿代尔绝对值。共轭不改变此绝对值，有理行列式 $\det J$ 的值为 $1$，标准矩阵的行列式也有值 $1$。故 $|\det X|_{\mathbb A}^2=1$，从正性得 $|\det X|_{\mathbb A}=1$。 [Lean 源码 · 取 Gram 等式两侧的行列式和阿代尔绝对值](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=65#L63)

### L73 Space.lintegral_encard_ne_top

设 $V=(J,X)$ 的秩为 $n$，$\Omega$ 为阿代尔 $n\times r$ 矩阵的紧集。要证

$$
\int_{\Gamma\backslash G}
\#\{\xi\in\operatorname{Mat}_{n\times r}(E):(XgX^{-1})^{-1}\xi\in\Omega\}\,dg<\infty .
$$

秩为零时群只有一个元素，Haar 测度有限，矩阵集合至多一个元素。下设 $n>0$ 且 $2r<n$。记 $d$ 为无穷位数，$D_x=\operatorname{diag}(2_\infty^{x_i})$，$a_+=\max(a,0)$。格点数是可数个可测指示函数之和，有理左平移置换这些指示函数的有理矩阵指标。 [Lean 源码 · 格点数的积分与秩条件](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=75#L67)

**规约基与格点数。** 对 $y=Xg$ 取有理基 $Y$ 和整数向量 $x$，使 $B=y^{-1}YD_x^{-1}$ 落在固定紧集且 $\sum_i x_i\le c$。后一结论用到 $|\det y|_{\mathbb A}=1$。若 $(XgX^{-1})^{-1}\xi\in\Omega$，则 $y^{-1}\xi\in X^{-1}\Omega$，而

$$
D_xY^{-1}\xi=B^{-1}y^{-1}\xi
$$

落在固定紧集。以 $Y^{-1}\xi$ 作新的有理变量，紧盒计数给出点数至多 $C_1\,2^{2drQ}$，其中 $Q=\sum_i(-x_i)_+$。 [数学证明 · 阿代尔规约基的紧性](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMahlerForms.lean#l54-exists_iscompact_profilebases) · [数学证明 · 伸缩盒计数](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean#l201-encard_le_of_dyadic_box) · [Lean 源码 · 用原格点到基坐标的注入计数](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=101#L94)

**为同一指数构造许多基。** 对每对 $i,j$ 取有理 $u_{ij}$，要求 $2_\infty^{-(x_i-x_j)_+}u_{ij}$ 有限处整且在每个无穷位的绝对值小于 $1$。当 $x_i\le x_j$ 时，由代数整数的共轭界得 $u_{ij}=0$。所以 $A=I+u^{\mathsf T}$ 按 $x$ 的顺序是单位三角矩阵。$D_x A D_x^{-1}$ 的各项有统一的阿代尔盒界，行列式为 $1$，故落在一个紧集。新基 $YA$ 的归一化矩阵为 $B D_x A D_x^{-1}$，也落在统一紧集 $M'$ 内。取 $M'$ 同时包含原来 $B$ 的紧集。Minkowski 第一定理的带重数形式下界合法 $u$ 的个数，从而得到至少

$$
C_2^{-1}\,2^{2dU},\qquad U=\sum_{i,j}(x_i-x_j)_+,
$$

个属于同一指数 $x$ 的不同基。 [数学证明 · 行列式下界给出紧性](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMahlerForms.lean#l28-iscompact_setof_le_ideleabs_det) · [数学证明 · 带格点重数的 Minkowski 第一定理](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean#l37-minkowski_first) · [Lean 源码 · 注入单位三角扰动并计算其数量](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=125#L107)

**核对指数余量。** 有理基的 Gram 矩阵非退化，所以有一个排列 $\pi$ 使每个对应项 $(Y^*JY)_{i,\pi(i)}$ 非零。归一化 Gram 项均在紧集内，有理离散性给出 $x_i+x_{\pi(i)}\ge b$。又 $\sum_i x_i\le c$，所以所有配对和还统一有上界 $2c-(n-1)b$，且 $\sum_i x_i\ge nb/2$。令

$$
B_+=\sum_{i,j}(x_i+x_j)_+,\qquad
H=\sum_i\left\lfloor |x_i|/2\right\rfloor .
$$

将 $x_j$ 换成 $-x_{\pi(j)}$，每项只差一个有界量，故 $B_+\le U+O(1)$。对所有 $x_j<0$ 的列，用 $(x_i-x_j)_+\ge x_i-x_j$ 并求和，得 $U\ge nQ-O(1)$。又 $H\le Q+\tfrac12\sum_i x_i\le Q+O(1)$。因为 $2r+1\le n$，

$$
2rQ+B_++H\le 2U+O(1),
$$

其中各常数均与 $g,x$ 无关。于是给每个规约基赋权 $C_3\,2^{-d(B_++H)}$，其中 $C_3$ 取足够大。仅累加上一段构造的基，其总权重已控制待估格点数。 [数学证明 · Gram 项的紧性](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMahlerForms.lean#l43-exists_compact_gram_entry) · [Lean 源码 · 由非零行列式选择排列](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=98#L94) · [Lean 源码 · 比较指数并使用 $2r<n$](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=117#L107)

**按 Gram 矩阵展开商积分。** 对每个指数 $x$ 和每个实际出现的 Gram 矩阵 $J'$，选一个基 $Y_0$ 及位置 $g_0$ 作代表。任何同 Gram 的有理基都唯一写成 $\gamma Y_0$，其中 $\gamma$ 是有理等距变换。若该基在 $g$ 处规约，则用 $Y_0$ 在 $g_0$ 的归一化基矩阵乘以 $\gamma Y_0$ 在 $g$ 的归一化基矩阵的逆，得到 $g_0^{-1}\gamma^{-1}g$ 的矩阵。因此它落在由 $M'(M')^{-1}$ 给出的固定紧集 $\mathcal K$。规约基数可用

$$
\sum_{\gamma\in\Gamma}1_{g_0\mathcal K}(\gamma^{-1}g)
$$

控制。对每个 $(x,J')$，轨道展开把这个和在商空间上的积分化成群上 $g_0\mathcal K$ 的体积，等于 $\operatorname{vol}(\mathcal K)<\infty$，对 $x,J'$ 一致。对固定 $x$，Hermitian 格点界给出至多 $C_4\,2^{dB_+}$ 个 Gram 矩阵。乘以每个基的权重后，$2^{dB_+}$ 消去，所剩上界为常数乘

$$
\sum_{x\in\mathbb Z^n}2^{-dH}
=\left(\sum_{a\in\mathbb Z}2^{-d\lfloor |a|/2\rfloor}\right)^n<\infty .
$$

单坐标级数按符号与奇偶分组后由几何级数收敛。这就证明格点数的商积分有限。 [数学证明 · 轨道积分展开](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l91-lintegral_orbitmeasure_lintegral) · [数学证明 · Hermitian 矩阵计数](#l48-encard_hermitian_le) · [Lean 源码 · 对每个指数与 Gram 类选代表并展开](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=93#L83) · [Lean 源码 · 用有理等距变换对基计数](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=106#L101) · [Lean 源码 · 对全部整数指数求和](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=127#L126)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=127#L73)

### L129 Space.isFiniteMeasure_quotMeasure

在上一条取 $r=0$，$\Omega$ 为零列矩阵的全空间。对每个 $g$，计数恰为 $1$。因此有限的格点积分就是商空间的总测度。 [Lean 源码 · 用空列矩阵把格点计数变成常数 $1$](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=131#L129)

### L135 typeKernel

给定每个无穷位上的参数 $l_v$，在无穷部分 $x=(x_v)_v$ 上取离散系列核 $e_{l_v}(x_v)$ 的有限乘积。 [Lean 源码 · 逐无穷位相乘](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=135#L133)

### L139 realConv

在无穷部分以 $k$ 对 $F$ 作右卷积，定义 $(R(k)F)(g)=\int_{G_\infty}k(x)F(g(x,1))\,dx$。 [Lean 源码 · 固定有限部分并积分无穷位右平移](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=139#L137)

### L143 finRightRep

把 $G_f$ 以 $a\mapsto(1,a)$ 嵌入全阿代尔群，再限制全群的右平移表示。所得表示中，$a$ 对 $F$ 的作用是 $g\mapsto F(g(1,a))$。 [Lean 源码 · 沿有限部分的嵌入限制表示](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=144#L141)

### L148 ThetaKernel

双群的 theta 核由连续表示 $\omega$ 与有界线性泛函 $\theta$ 给出，值为 $\theta(\omega(g,h)f)$。定义另要求有理点从左平移 $g,h$ 时该值保持不变，因而可在两个有理商空间上使用。 [Lean 源码 · 表示、连续性和有理不变性条件](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=153#L146)

### L159 Space.IsAutomorphic

自守函数须连续，在左侧由有理子群 $\Gamma$ 固定，在右侧由有限阿代尔群的某个开子群固定。最后一个条件给出有限水平。 [Lean 源码 · 自守性的三个条件](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=162#L157)

### L164 Space.isAutomorphic_const

常数函数连续，任意左右平移都保持函数值，故可取整个有限阿代尔群为右侧开子群，得到自守性。 [Lean 源码 · 常数的连续性和左右不变性](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source#L164)

### L168 Space.petersson

Petersson 配对取 $\overline{F(g)}F'(g)$ 在有理商空间上的积分。因此它采用第一变量共轭、第二变量线性的约定。 [Lean 源码 · 定义 Petersson 配对](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=168#L166)

### L174 Space.IsForm

型为 $e$ 的形式是有界自守函数，并且当 $e$ 可积时，以 $e$ 在无穷部分右卷积会固定该函数。 [Lean 源码 · 有界性和卷积固定条件](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=176#L172)

### L182 Space.IsAutomorphic.map₂

设 $F,F'$ 自守且 $\varphi:\mathbb C^2\to\mathbb C$ 连续。复合函数 $g\mapsto\varphi(F(g),F'(g))$ 连续并保持左侧有理不变性。把 $F,F'$ 的两个有限水平取交，仍为开子群且同时固定这两个值，故复合函数自守。 [Lean 源码 · 对两个有限水平取交](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=185#L180)

### L187 Space.IsAutomorphic.conj

复共轭连续，将它作为 $\varphi$ 只作用于第一变量，即可用上一条得到 $\overline F$ 的自守性。 [Lean 源码 · 将复共轭代入连续复合引理](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source#L187)

### L189 Space.IsAutomorphic.comp_mul_right

对自守的 $F$ 取 $F_a(g)=F(ga)$。右平移连续且与左有理平移交换。若 $K$ 固定 $F$，则 $a_f K a_f^{-1}$ 固定 $F_a$，因为 $g(1,a_fk a_f^{-1})a=ga(1,k)$。共轭像仍为开子群，故 $F_a$ 自守。 [Lean 源码 · 共轭有限水平以适应右平移](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=192#L189)

### L196 Space.IsAutomorphic.eq_zero_of_petersson_self

$F\in L^2$ 使 $|F|^2$ 可积。若 Petersson 自配对为零，则非负函数 $|F|^2$ 的积分为零，故 $F=0$ 在商测度下几乎处处成立。零集对左侧有理作用稳定，商测度的展开及 Haar 测度对开集的正性说明零集在全群中稠密。由连续性，$F$ 处处为零。 [数学证明 · 商测度下几乎处处成立的不变性质在全群稠密](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l82-dense_of_ae_orbitmeasure) · [Lean 源码 · 从非负自配对得到稠密零集](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=201#L194)

### L203 Space.IsForm.isBoundedMeasurable

形式的定义给出有界性和连续性，连续性推出可测性。所以形式是有界可测函数。 [Lean 源码 · 合并定义中的两项性质](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=204#L203)

### L206 Space.IsForm.memLp

有界可测的形式在 $L^\infty$ 中。商测度有限，由 $L^p$ 指数的包含关系，它也在 $L^2$ 中。 [Lean 源码 · 用有限商测度从 $L^\infty$ 降到 $L^2$](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=207#L206)

### L209 Space.IsForm.comp_mul_right

右乘有限元保留自守性和有界性。有限元 $(1,a)$ 与参与卷积的每个无穷元 $(x,1)$ 交换，所以右平移与 $R(e)$ 交换，保留卷积固定条件。 [Lean 源码 · 分别核对平移后的自守性和固定性](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=210#L209)

### L214 Space.Form

型为 $e$ 的形式构成复线性子空间。零函数满足定义。对两个形式取线性组合，连续性和自守性由连续复合引理给出，有界性来自三角不等式。当 $e$ 可积时，因形式有界，卷积的各被积项都可积，故可按积分线性性逐项使用固定条件。将此子空间作为类型，继承加法、零和加法逆元，也继承逐点复数乘法，因而得到 `AddCommGroup` 和 `Module ℂ`。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=218#L214)

### L220 形式的函数求值

一个形式由函数及其满足型条件的证明组成。求值时取底层函数。 [Lean 源码 · 以底层函数提供求值](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source#L220)

### L222 Space.peterssonCore

每个形式都在 $L^2$，两者的 Petersson 配对等于对应 $L^2$ 类的内积，因为更换几乎处处相等的代表不改变积分。由此得到共轭对称性、加法与数乘相容性以及自配对非负性。若自配对为零，自守函数的 Petersson 正定性说明原函数处处为零，所以这给出形式空间上的内积公理。 [数学证明 · 自配对为零推出函数为零](#l196-spaceisautomorphiceq_zero_of_petersson_self) · [Lean 源码 · 从 $L^2$ 内积继承公理并验证正定性](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=225#L222)

### L227 形式空间的范数群结构

内积公理给出范数 $\|F\|=\sqrt{\langle F,F\rangle}$，由标准的内积到范数构造得到形式空间的赋范加法群结构。 [Lean 源码 · 由 Petersson 内积公理构造范数](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source#L227)

### L229 形式空间的内积空间结构

在由 Petersson 配对诱导的范数下，应用已有构造将内积公理提升为复内积空间结构。 [Lean 源码 · 用内积公理安装内积空间实例](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source#L229)

### L232 Space.formRep

因右乘有限阿代尔元保持型为 $e$ 的形式，该子空间在有限阿代尔群的右平移表示下稳定。限制表示便得到形式空间上的作用。 [Lean 源码 · 将右平移表示限制到形式子空间](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=233#L231)
