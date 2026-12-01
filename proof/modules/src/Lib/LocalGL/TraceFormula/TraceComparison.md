# 不同无穷位符号的酉群迹比较

### L40 eq_of_pow_mulVec_eq

设 $P=\operatorname{charpoly}(A)$ 不可约，$N=|n|$，$y\ne0$，且对 $0\le j\le N$ 有 $A^jy=B^jy$。从次数小于 $N$ 的多项式空间到 $F^n$ 取线性映射 $q\mapsto q(A)y$。若 $q(A)y=0$，则 $q(A)$ 不可逆，故 $q$ 与 $P$ 不互素。由不可约性得 $P\mid q$，而次数低于 $N=\deg P$，故 $q=0$。所以 $N$ 个向量 $(A^j y)_{0\le j<N}$ 线性无关，构成基。对每个 $j<N$，有 $B(A^jy)=B(B^jy)=B^{j+1}y=A^{j+1}y$，因为 $j+1\le N$。两矩阵在基上相同，故 $A=B$。 [多项式矩阵求值的可逆判据](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean#l37-isunit_aeval_iff_iscoprime) · [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTraceFormula%2FTraceComparison.lean&view=source&end=46#L40)

### L50 frameClass

将有限框架 $x$ 投到右陪集 $x\,U(1)$，与有理矩阵 $y$ 和固定标记 $0$ 组成三元组，取 $\mathrm{GL}_n(E)$ 的轨道。群作用在第一坐标是左乘，在第二坐标是共轭，在标记上平凡。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTraceFormula%2FTraceComparison.lean&view=source&end=51#L50)

### L53 frameClass_eq_iff

由轨道商的相等判据，两类相等当且仅当有 $z$ 把 $(x'U(1),y',0)$ 送到 $(xU(1),y,0)$。第一坐标相等恰为 $x^{-1}\operatorname{toFinGL}(z)x'\in U(1)$，第二坐标相等恰为 $zy'z^{-1}=y$，标记相同。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTraceFormula%2FTraceComparison.lean&view=source&end=55#L53)

### L61 Space.geometricTerm

对 $c=x^{-1}V.\mathrm{ratEmbed}(\gamma)x$，取其无穷端的 $k(c_\infty)$，乘上有限端的指示函数 $\mathbf1_\Omega(c_f)$，即相应的几何项。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTraceFormula%2FTraceComparison.lean&view=source&end=62#L61)

### L66 Space.orbitalIntegral

沿有理酉群中条件 $\mathrm{frameClass}(V.x_f,\gamma)=c$ 的纤维求和。每个加项是在 $V$ 的商测度下对 $\gamma$ 的几何项积分。这里定义采用无限和，后面的展开引理提供所需可积性和求和依据。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTraceFormula%2FTraceComparison.lean&view=source&end=67#L66)

### L69 Space.mem_U_one_iff_gram_eq

由标准框架的 Gram 条件，$V.x_f^*V.JV.x_f=1$。因此 $V.x_f^{-1}\operatorname{toFinGL}(z)y$ 的标准 Gram 矩阵为 $y^*\operatorname{map}(z^*V.Jz)y$。它属于 $U(1)$ 恰当此矩阵为 $1$。与已知的 $y^*\operatorname{map}(\beta)y=1$ 相比，消去可逆的 $y$ 和 $y^*$，再用有理矩阵到有限阿代尔矩阵的单射，得到当且仅当 $z^*V.Jz=\beta$。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTraceFormula%2FTraceComparison.lean&view=source&end=72#L69)

### L74 Space.measurable_geometricTerm

共轭映射 $x\mapsto x^{-1}V.\mathrm{ratEmbed}(\gamma)x$ 连续，故两个坐标均可测。$\Omega$ 是紧集，因而是 Borel 集，指标函数可测。假设 $k$ 可测，故几何项是两个可测因子的乘积。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTraceFormula%2FTraceComparison.lean&view=source&end=75#L74)

### L79 Space.irreducible_charpoly_of_local

设有限共轭 $x^{-1}V.\mathrm{embFin}(\gamma)x$ 属于 $\Omega$。由 $\Omega$ 的局部假设，这个矩阵在某有限位的分量具有不可约特征多项式。该分量与 $\gamma$ 的局部基变换共轭，故其特征多项式是有理特征多项式的系数基变换。原多项式首一，任何非平凡首一分解在基变换后仍保次数，所以原多项式不可约。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTraceFormula%2FTraceComparison.lean&view=source&end=81#L79)

### L89 Space.orbitalIntegral_unfold

设秩为正，$\Omega$ 紧并满足上一条的局部不可约性。假设可测核 $k$ 满足 $|k(g)|N(g)^B\le C$，其中 $N(g)$ 是各无穷位算子范数的乘积。固定 $x$，写 $c_\gamma=x^{-1}V.\mathrm{ratEmbed}(\gamma)x$，只考虑 $(c_\gamma)_f\in\Omega$ 的 $\gamma$，并置 $N_\gamma=\prod_w\|(c_\gamma)_w\|$。有 $N_\gamma\ge1$，且它支配每个无穷位的算子范数。移动格 $\Lambda_x$ 中非零向量范数的下确界 $m_x$ 正，由第一极小值的正性得到。格含非零向量，因为可将非零有理向量乘以非零整数放入其中。取 $y\in\Lambda_x\setminus\{0\}$，使 $\|y\|_x<2m_x$。 [各无穷位算子范数的乘积界](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean#l69-le_prod_opnorm)

由格的统一清分母界，存在固定整数 $a\ge1$，对所有这些 $\gamma$，乘 $a\gamma$ 保持 $\Lambda_x$，并将范数至多放大 $aN_\gamma$ 倍。故对 $d=|n|$，取向量组
$$
F_\gamma=((a\gamma)^j y)_{0\le j\le d}
$$
它在无穷坐标的乘积空间中取各 $j$ 的最大范数，故范数至多 $2m_x a^dN_\gamma^d$。若 $\gamma\ne\gamma'$，两向量组不同，因为局部不可约性推出有理特征多项式不可约，而各次幂在同一非零向量上的作用可恢复矩阵。故某个坐标之差为非零格向量，两组距离至少 $m_x$。 [格的统一清分母界](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean#l54-exists_smul_mulvec_mem_latticeball) · [由向量的各次幂轨道确定矩阵](/proof/notes?file=src%2FLib%2FLocalGL%2FTraceFormula%2FTraceComparison.lean#l40-eq_of_pow_mulvec_eq)

实乘积空间维数为 $D=[E:\mathbb Q]d(d+1)$。将分离点求和引理用于分离距离 $m_x$、增长量 $N_\gamma^d$ 及指数 $2D$。它给 $\sum_\gamma N_\gamma^{-2Dd}$ 一个与 $x$ 无关的界 $2(1+4a^d)^D$。由于 $B\ge16[E:\mathbb Q](d+1)^3\ge2Dd$ 且 $N_\gamma\ge1$，几何项的绝对值至多 $|C|N_\gamma^{-2Dd}$。支撑外各项为零。商测度有限，故绝对值之和在 $\Gamma\backslash G$ 上可积。 [分离点的倒数幂求和界](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l130-tsum_le_of_separated)

有理矩阵群 $\mathrm{GL}_n(E)$ 可数。框架类的等价条件与 Gram 等式说明，固定框架后的同一纤维恰是有理酉群的共轭轨道，其稳定子为中心化子。共轭变换使几何项沿相应左平移等变。由轨道求和积分公式，每个几何项在中心化子的像下左不变，并在该像的商测度下可积。其商积分等于该纤维在原商上逐项积分之和。绝对可积性允许交换积分与和，再按类分组，得到题设类和。 [框架类的等价判据](/proof/notes?file=src%2FLib%2FLocalGL%2FTraceFormula%2FTraceComparison.lean#l53-frameclass_eq_iff) · [沿共轭轨道展开积分](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FCocompactIntegrable.lean#l132-integral_tsum_orbit) · [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTraceFormula%2FTraceComparison.lean&view=source&end=124#L89)

### L132 Space.elliptic_of_integral_ne_zero

设 $e$ 是上述阶数的尖点核，某个有理点 $\gamma$ 的轨道积分非零。于是有一点的几何项非零，因而对应有限分量属于 $\Omega$，推出特征多项式不可约。$\gamma$ 已保持 $V.J$，只须证明每个无穷位的每个编号根 $r$ 满足 $|r|=1$。 [尖点核的衰减及矩条件](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean#l74-iscuspkernel) · [由局部条件推出不可约性](/proof/notes?file=src%2FLib%2FLocalGL%2FTraceFormula%2FTraceComparison.lean#l79-spaceirreducible_charpoly_of_local)

固定无穷位 $w$ 及编号 $i$。根互异，可选逆特征基矩阵 $k$，使 $k\gamma_wk^{-1}$ 是按该次序排列的对角矩阵。令 $Q$ 保留 $k$ 的第 $i$ 行，其余行置零。于是 $Q\ne0$ 且 $Q\gamma_w=rQ$。与 $\gamma$ 交换的有理点在相同基中对角，所以在该行上也按非零标量作用。定义 $H(z)=\log\|Qz_w\|$。左乘 $\gamma_\infty$ 使 $H$ 增加 $\ell=\log|r|$；左乘中心化子元素也只增加一个与 $z$ 无关的常数。对于右乘 $b$ 则有
$$
|H(zb)-H(z)|\le \|(b_w)\|\le N(b),\qquad N(b)=\prod_v\|b_v\|.
$$
确实，分别以 $b_w$ 和 $b_w^{-1}$ 应用算子范数的次乘性取对数，再用 $\|b_w^{-1}\|=\|b_w\|$ 与 $\log t\le t$。

在中心化子的商测度与两个无穷群 Haar 测度的积上，记 $a(x)=(x^{-1}V.\mathrm{ratEmbed}(\gamma)x)_\infty$，$I(x)$ 为该共轭的有限端指示函数，且令 $v=u^{-1}y^{-1}a(x)$。考虑三重卷积核
$$
P(x,y,u)=I(x)e(y)e(u)e(v).
$$
令 $A=H(x_\infty y)-H(x_\infty)$，$D=H(x_\infty yu)-H(x_\infty y)$，$F=\ell+H(x_\infty)-H(x_\infty yu)$。于是 $A+D+F=\ell$。权 $1,A,D,A+D$ 的绝对值均以 $N(y)N(u)$ 控制，其中对 $A+D$ 直接用右乘 $yu$ 的界及 $N(yu)\le N(y)N(u)$。用 $e$ 的衰减及 $N(a(x))\le N(y)N(u)N(v)$，其加权核的绝对值被下式控制：
$$
C I(x)N(a(x))^{-B}
\bigl(|e(y)|N(y)^{B+1}\bigr)
\bigl(|e(u)|N(u)^{B+1}\bigr).
$$
第一因子由 L89 对 $k=N^{-B}$ 的结论可积，后两个因子由 cusp 核的矩条件可积。因此这些核可积，$FP$ 也由 $F=\ell-A-D$ 可积。

循环换元 $(x,y,u)\mapsto(x(y,1),u,v)$ 保持 $P$，因为新第三卷积变量为 $y$，而有限分量不变。它把权 $A$ 变为 $D$、$D$ 变为 $F$，后者用 $x_\infty yuv=\gamma_\infty x_\infty$。核和各权在左中心化子作用下不变，因 $H$ 增加的常数在差值中抵消。先固定 $y$ 在商测度中右平移 $x$，写 $x'=x(y,1)$。此后固定 $x'$，换元 $(y,u)\mapsto(u,u^{-1}a(x')y^{-1})$ 由 Haar 测度的左平移与取逆不变性保持积测度。用商测度的右平移公式、倾斜积换元及 Fubini，三个加权积分相等。 [轨道商测度的右平移公式](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean#l168-identdistrib_orbitmeasure_mul_right) · [倾斜积换元](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean#l63-integral_skew_product)

合并 $y,u$ 为 $t=yu$ 时，权 $A+D$ 化为 $H(x_\infty t)-H(x_\infty)$。卷积幂等 $e*e=e$ 把前两项合成一个核，故 $\int(A+D)P=\int AP$。于是 $\int DP=0$，循环等式使其余两项也为零。两次使用卷积幂等还给 $\int P=\int I(x)e(a(x))$。由 $A+D+F=\ell$，可知 $\ell$ 乘原轨道积分为零。该积分非零，故 $\log|r|=0$，而 $r\ne0$ 意味着 $|r|=1$。编号根列尽所有根，所以该点是乘子为 $1$ 的椭圆相似。 [编号根列尽全部根](/proof/notes?file=src%2FLib%2FLocalGL%2FTraceFormula%2FChangingSigns.lean#l50-roots_eq_map_numberedroots) · [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTraceFormula%2FTraceComparison.lean&view=source&end=181#L132)

### L195 Space.exists_trace_eq

设 $E$ 稳定不分歧且无穷位数为偶数，秩为正。设 $K$ 是层级，$\Omega=hK$ 的每个点在某有限位有不可约特征多项式，型核 $e$ 满足所需的尖点衰减，参数满足间隔条件。记 $v=\operatorname{vol}(K)>0$，以 $S_V(c)$ 表示在 $V$ 上由 $e$ 和 $\Omega$ 给出的第 $c$ 类积分。轨道展开引理适用，由此 $\sum_c S_V(c)$ 等于几何侧的总积分。 [类积分的绝对收敛与展开](/proof/notes?file=src%2FLib%2FLocalGL%2FTraceFormula%2FTraceComparison.lean#l89-spaceorbitalintegral_unfold)

**迹与几何侧。** 取以 $x^{-1}$ 为参数的 Poincaré 核形式 $k_x$。对 $K$ 不变形式 $f$，展开 Petersson 内积中的有理群和，再用商积分公式化为全群积分。左平移积分变量后，有限端由 $K$ 不变性给体积 $v$，无穷端由卷积再生给 $f(x)$。故 $\langle k_x,f\rangle=v f(x)$，并且 $f$ 有界、$e$ 可积、$K$ 体积有限保证此处的乘积可积。将 $k_{x(1,h)}$ 按正交归一基展开，在 $x$ 处取共轭值，得 $v\sum_i\overline{b_i(x)}b_i(x(1,h))$。用 Poincaré 核的求和公式，同一值也是几何项之和，因其有限端条件为 $h^{-1}(x^{-1}\gamma x)_f\in K$。在商上积分并交换有限基和，得到迹 $v^{-1}\sum_c S_V(c)$。 [Poincaré 核形式](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FReproducingKernel.lean#l98-spaceexists_kernel_form) · [由商积分展开为群积分](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean#l92-integral_quotmeasure_tsum)

**选定正定参考类。** 令 $A$ 为全正符号、乘子 $1$、有限 Gram 矩阵为 $1$ 的框架类集合。对 $a\in A$ 取代表 $(u_a,y_a)$，其在 $w$ 的编号根 $z_{a,w}$ 互异，且都在单位圆上。对一族排列 $\sigma=(\sigma_w)_w$，置 $\varepsilon_{\sigma,w}=s\circ\sigma_w^{-1}$。每位重排保留整个符号乘积，且无穷位数为偶数，故所有位置的符号乘积为 $1$。符号变换引理给出双射 $f_\sigma$，将 $A$ 送到 $\varepsilon_\sigma$ 型类。相应有限框架 $x$ 是将 $u_a$ 左乘一个与 $y_a$ 的中心化子交换的矩阵所得，故两框架对中心化子及 $y_a$ 的有限端共轭一致。 [椭圆类的符号变换](/proof/notes?file=src%2FLib%2FLocalGL%2FTraceFormula%2FChangingSigns.lean#l105-exists_hassigntype_mul_iff)

由特征基引理及插值的节点取值，$\varepsilon_\sigma$ 型框架可拼成符号为 $s$ 的空间 $Y$，其有限框架为 $x$，无穷端 $y_a$ 在第 $w$ 处的对角元为 $z_{a,w}\circ\sigma_w$。从全正参考类同样构造定号空间 $X_a$。在 $X_a$ 的中心化子有限端像上取计数截断函数 $\beta_a$，其在每个轨道上的和为 $1$。用有理等距 $b$ 和全阿代尔平移 $g$ 将 $Y$ 与给定空间 $V$ 比较。框架类等价条件和 Gram 公式表明有理像代表同一框架类。$X_a$ 与 $Y$ 中的中心化子有限端像一致，因为框架共轭一致，而 Gram 保持性可在有限端检测。$Y$ 到 $V$ 的有理等距又双射地对应中心化子，故 $\beta_a((g^{-1}x)_f)$ 是给定空间上的截断函数，其计数和沿该双射保持为一。在商积分中插入此权，平移 $x$，将实端与有限端积分分开，得到
$$
S_V(f_\sigma(a))=C_a\prod_w I_{a,w}(\sigma_w),
$$
其中 $C_a$ 是以 $\beta_a$ 加权的有限端积分，只依赖参考类与 $\Omega$。$I_{a,w}(\sigma_w)$ 为局部离散级数核在对角元 $z_{a,w}\circ\sigma_w$ 的共轭轨道积分。 [有相同符号的空间间的阿代尔搬移](/proof/notes?file=src%2FLib%2FAdelic%2FLandherr%2FLandherr.lean#l91-spaceexists_eq_move) · [在轨道积分中插入截断](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l62-iscutoffintegral_orbitmeasure)

**按根的次序计重。** 若 $S_V(c)$ 非零，则该类的有理纤维非空。展开公式及椭圆性引理表明相应有理点是椭圆相似。框架类的等价条件及 Gram 公式传递正定性，故 $c\in f_\sigma(A)$ 当且仅当该代表在每个位 $w$ 的编号特征线满足 $\varepsilon_\sigma$ 的符号要求。具体地，特征基中的实对角元 $d_{w,i}$ 非零，需要 $d_{w,i}\varepsilon_{\sigma,w,i}>0$。Sylvester 惯性定律给出这些正负号的重数与 $s$ 相同。故每个位允许的排列构成保持 $s$ 的子群 $\{\tau:s\circ\tau=s\}$ 的一个陪集。每个非零类于是恰出现
$$
M_s=\prod_w\#\{\tau\in\operatorname{Perm}(n):s\circ\tau=s\}>0
$$
次。零项可以计入和，绝对可和性允许所有子和与有限重排。 [非零轨道积分推出椭圆性](/proof/notes?file=src%2FLib%2FLocalGL%2FTraceFormula%2FTraceComparison.lean#l132-spaceelliptic_of_integral_ne_zero) · [Sylvester 惯性定律](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FValuedMatrix.lean#l67-sylvester_law_of_inertia)

最后对所有 $\sigma$ 求和，有限分配律把和分成各 $w$ 的排列和。参数的间隔条件及 $z_{a,w}$ 的互异性允许用 Harish–Chandra 的轨道积分公式。该处排列和乘符号 $(-1)^{\#\mathrm{oppositePairs}(s)}$，等于保持 $s$ 的排列数乘同参数紧形式特征标的共轭值。符号在偶数个位的乘积为 $1$，故每个 $a$ 的结果是 $M_s C_a\prod_w\overline{\chi_{l_w}(z_{a,w})}$。按类计重的另一边是 $M_s\sum_c S_V(c)$。消去 $M_s$，再除以体积 $v$，共同迹为 $v^{-1}\sum_{a\in A}C_a\prod_w\overline{\chi_{l_w}(z_{a,w})}$。它与 $s,V,b$ 无关。 [Harish–Chandra 的轨道积分公式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FFormalDegree.lean#l265-orbitalharish_chandra_degree_and_orbital) · [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTraceFormula%2FTraceComparison.lean&view=source&end=283#L195)
