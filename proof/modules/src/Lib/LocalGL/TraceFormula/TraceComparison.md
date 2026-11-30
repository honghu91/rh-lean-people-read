# 不同无穷位符号的酉群迹比较

### L40 eq_of_pow_mulVec_eq

记 $N=|n|$、$P=\operatorname{charpoly}(A)$。考虑从次数小于 $N$ 的多项式空间到 $F^n$ 的线性映射 $q\mapsto q(A)y$。若 $q(A)y=0$，因 $y\ne0$，$q(A)$ 不可逆。由 `isUnit_aeval_iff_isCoprime`，$q$ 与 $P$ 不互素。$P$ 不可约，故 $P\mid q$，而次数小于 $N=\deg P$，故 $q=0$。因此单项式基的像 $(A^j y)_{0\le j<N}$ 线性无关，且正好有 $N$ 个向量，所以是基。对每个 $j<N$，$B(A^jy)=B(B^jy)=B^{j+1}y=A^{j+1}y$，其中最后一次用了 $j+1\le N$。故 $A$ 与 $B$ 在基上相等。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTraceFormula%2FTraceComparison.lean&view=source&end=46#L40)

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

$x\mapsto x^{-1}V.\mathrm{ratEmbed}(\gamma)x$ 连续，故其两坐标可测。$\Omega$ 紧，故是 Borel 集，其指示函数可测。将两个可测因子相乘即得。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTraceFormula%2FTraceComparison.lean&view=source&end=75#L74)

### L79 Space.irreducible_charpoly_of_local

由有限端假设，$x^{-1}V.\mathrm{embFin}(\gamma)x$ 在某有限位的矩阵具有不可约特征多项式。该处的矩阵与 $\gamma$ 的基变换共轭，所以由 `charpoly_map`，其特征多项式正是有理特征多项式的系数基变换。原多项式首一，应用 `irreducible_of_irreducible_map` 得原多项式不可约。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTraceFormula%2FTraceComparison.lean&view=source&end=81#L79)

### L89 Space.orbitalIntegral_unfold

先证绝对收敛。固定 $x$，记 $c_\gamma=x^{-1}V.\mathrm{ratEmbed}(\gamma)x$，只考虑 $(c_\gamma)_f\in\Omega$ 的 $\gamma$。记 $N_\gamma=\prod_w\|(c_\gamma)_w\|$。`le_prod_opNorm` 给出 $N_\gamma\ge1$ 且它支配每个无穷位的算子范数。在移动后的格 $\Lambda_x$ 中，非零向量范数的下确界 $m_x$ 为正，由第一极小值的正性得到。该格有非零向量，因为可用非零整数将任意非零有理向量乘入格中。取 $y\in\Lambda_x\setminus\{0\}$，使 $\|y\|_x<2m_x$。

由 `exists_smul_mulVec_mem_latticeBall`，有固定整数 $a\ge1$，对这些 $\gamma$，乘以 $a\gamma$ 保持 $\Lambda_x$，并将范数至多放大 $aN_\gamma$ 倍。因此对 $d=|n|$，向量组
$$
F_\gamma=((a\gamma)^j y)_{0\le j\le d}
$$
在格的无穷坐标的乘积空间中范数至多为 $2m_x a^d N_\gamma^d$，这里在各 $j$ 的坐标上取最大范数。若 $\gamma\ne\gamma'$，其向量组不同，因为 L79、L40 表明相同的各次幂作用会推出两矩阵相等。某个坐标之差于是为非零格向量，两组的距离至少 $m_x$。

实乘积空间维数为 $D=[E:\mathbb Q]d(d+1)$。将 `tsum_le_of_separated` 用于上述点、分离距离 $m_x$、增长因子 $N_\gamma^d$ 和指数 $2D$。所得 $\sum_\gamma N_\gamma^{-2Dd}$ 的界为 $2(1+4a^d)^D$，与 $x$ 无关。由 $B\ge16[E:\mathbb Q](d+1)^3\ge2Dd$ 及 $N_\gamma\ge1$，几何项绝对值至多为 $|C|N_\gamma^{-2Dd}$。支撑之外的项为零。商测度有限，所以绝对值总和在 $\Gamma\backslash G$ 上可积。

最后 $\mathrm{GL}_n(E)$ 可数。`frameClass_eq_iff` 与 L69 表明，固定框架后同一纤维恰是有理酉群的一个共轭轨道，其稳定子是中心化子。共轭下几何项满足相应的左平移等变性。由 `integral_tsum_orbit`，每个几何项左不变于中心化子的像，并在该像的商测度下可积，积分等于该纤维在原商下的逐项积分之和。绝对可积性再允许先交换积分与和，继而按类分组，得到所述 `HasSum`。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTraceFormula%2FTraceComparison.lean&view=source&end=124#L89)

### L132 Space.elliptic_of_integral_ne_zero

非零积分给出几何项不为零的一点，故相应有限部分属于 $\Omega$。L79 给出特征多项式不可约。有理点 $\gamma$ 已保持 $V.J$，只须证每个无穷位上的每个编号根 $r$ 都满足 $|r|=1$。

固定 $w$ 及编号 $i$。这些根互异，由 L57 和特征基引理取可逆矩阵 $k$ 将 $\gamma$ 的实群分量在 $w$ 对角化。令 $Q$ 为 $k$ 的第 $i$ 行所在的矩阵，其余行置零。它非零，且 $Q\gamma_w=rQ$。任何与 $\gamma$ 交换的有理点在同一特征基中也是对角的，故也以一个非零标量作用在 $Q$ 上。定义 $H(z)=\log\|Qz_w\|$。由范数的齐次性，左乘 $\gamma_\infty$ 给 $H$ 加上 $\ell=\log|r|$，左乘中心化子中的元素也只加上一个与 $z$ 无关的常数。右乘 $b$ 造成的变化满足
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

循环换元 $(x,y,u)\mapsto(x(y,1),u,v)$ 保持核 $P$，并依次将权 $A$ 变为 $D$、$D$ 变为 $F$。后一个等式使用 $x_\infty yuv=\gamma_\infty x_\infty$。这些权及核对左中心化子不变，因为 $H$ 的常数变化在差值中抵消。为验证换元保持积分，先对固定 $y$ 在商测度中右平移 $x$。写 $x'=x(y,1)$，剩余换元为 $(y,u)\mapsto(u,u^{-1}a(x')y^{-1})$，对固定 $x'$ 由无穷群 Haar 测度的左平移和取逆不变性保持积测度。用 `identDistrib_orbitMeasure_mul_right`、`integral_skew_product` 和 Fubini，得三种加权积分相等。

另一方面，将 $y,u$ 合并为 $t=yu$，用 $e*e=e$，有 $\int(A+D)P=\int AP$，因为合并后的权是 $H(x_\infty t)-H(x_\infty)$。所以 $\int DP=0$，循环等式给出其余两个也为零。两次使用卷积幂等同样给出 $\int P=\int I(x)e(a(x))$。所以 $\ell$ 乘原轨道积分为零。原积分非零，故 $\log|r|=0$。由于 $r\ne0$，得 $|r|=1$。对全部编号根应用，再用 L50 枚举所有根，就得乘子为 $1$ 的椭圆相似性。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTraceFormula%2FTraceComparison.lean&view=source&end=181#L132)

### L195 Space.exists_trace_eq

记 $\Omega=hK$、$v=\operatorname{vol}(K)>0$，$S_V(c)$ 为 $V$ 上该型核和 $\Omega$ 的第 $c$ 类积分。L89 适用，因为 $\Omega$ 紧且满足给定的局部不可约性，cusp 核给出所需衰减。所得 $\sum_c S_V(c)$ 等于几何侧的总积分。

**迹与几何侧。** 由 `exists_kernel_form` 取以 $x^{-1}$ 为参数的 Poincaré 核形式 $k_x$。对 $K$-不变形式 $f$，展开 Petersson 内积中的有理群和，用 `integral_quotMeasure_tsum` 化为全群积分。将积分变量左平移到 $x$ 后，有限端的 $K$-不变性使其积分给出 $v$，无穷端按形式的卷积再生性质给出 $f(x)$，所以 $\langle k_x,f\rangle=v f(x)$。此处乘积可积由 $f$ 有界、$e$ 可积和 $K$ 体积有限得到。将 $k_{x(1,h)}$ 按正交归一基展开并在 $x$ 处取共轭值，得到 $v\sum_i\overline{b_i(x)}b_i(x(1,h))$。Poincaré 核的同一值是几何项之和，因为其有限端要求 $h^{-1}(x^{-1}\gamma x)_f\in K$。对商积分并交换有限基和，迹即 $v^{-1}\sum_c S_V(c)$。

**给每个正定参考类固定有限部分。** 令 $A$ 为符号全为 $1$ 的框架类集合，乘子为 $1$，有限 Gram 为 $1$。对 $a\in A$ 选见证 $(u_a,y_a)$。不可约特征多项式的编号根 $z_{a,w}$ 互异，且在单位圆上。对一族排列 $\sigma=(\sigma_w)_w$，置 $\varepsilon_{\sigma,w}=s\circ\sigma_w^{-1}$。按处重排不改变符号乘积，同一乘积取偶数次得 $1$。应用 L105 的符号变换，得到把 $A$ 映到 $\varepsilon_\sigma$ 型类集合的双射 $f_\sigma$。相应有限框架 $x$ 由 $u_a$ 左乘一个与 $y_a$ 的有理中心化子交换的矩阵所得。因此 $u_a$ 与 $x$ 对中心化子及对 $y_a$ 自身的有限端共轭完全相同。

由 L80 的特征基及 L62 的插值等式，$\varepsilon_\sigma$ 型的框架可拼成符号为 $s$ 的空间 $Y$。它的有限框架为 $x$，无穷端在第 $w$ 处的 $y_a$ 是对角元 $z_{a,w}\circ\sigma_w$。对全正参考类同理可构造定号空间 $X_a$。在 $X_a$ 的中心化子有限像上取计数截断函数 $\beta_a$，其沿每个轨道的和为 $1$。用 `Space.exists_eq_move` 将 $Y$ 经有理等距 $b$ 和全阿代尔平移 $g$ 与给定的 $V$ 比较。L53、L69 表明有理像仍代表同一个框架类。$X_a$ 与 $Y$ 中中心化子在有限端的像相同，因为框架共轭相同，而 L69 以有限端酉性刻画哪些有理元素保持 Gram 矩阵。$Y$ 到 $V$ 的有理等距又对应双射中心化子，因此 $\beta_a((g^{-1}x)_f)$ 是 $V$ 上相应商积分的截断函数，计数和可沿中心化子的单射重编号核对。由 `IsCutoff.integral_orbitMeasure` 插入此权，平移 $x$ 并按实端有限端分离。得到
$$
S_V(f_\sigma(a))=C_a\prod_w I_{a,w}(\sigma_w),
$$
其中 $C_a$ 是有限端以 $\beta_a$ 加权的同一积分，只依赖参考类和 $\Omega$。$I_{a,w}(\sigma_w)$ 是局部离散级数核在对角元 $z_{a,w}\circ\sigma_w$ 的共轭轨道积分。

**按根的次序计重。** 非零的 $S_V(c)$ 必有一个有理点代表，否则定义中的纤维为空。L89 将该类积分识别为轨道积分，L132 于是给出椭圆性。L53、L69 及多项式求值与共轭相容说明，$c\in f_\sigma(A)$ 恰当这个代表的 Gram 形式在第 $w$ 位的各编号特征线上具备所要求的符号。具体地，在 L80 的特征基中，此条件是每个非零实 Gram 对角元 $d_{w,i}$ 乘 $\varepsilon_{\sigma,w,i}$ 为正。Sylvester 惯性定律说明各位这些正负号与 $s$ 有相同重数，因此每位允许的排列构成 $\{\tau:s\circ\tau=s\}$ 的一个陪集。于是每个非零类恰出现
$$
M_s=\prod_w\#\{\tau\in\operatorname{Perm}(n):s\circ\tau=s\}>0
$$
次。零项可以直接计入和。L89 的绝对可和性保证所有子和与有限重排合法。

最后对所有 $\sigma$ 求和，先应用有限乘积的分配律，再在每个 $w$ 用 `Orbital.harish_chandra_degree_and_orbital`。间隔假设保证可应用该式，$z_{a,w}$ 互异保证正则性。该公式在每位给出符号 $(-1)^{\#\mathrm{oppositePairs}(s)}$、保持 $s$ 的排列数，及同参数紧形式特征标的共轭值。符号在偶数个位相乘为 $1$。因此对每个 $a$ 的所得值为 $M_s C_a\prod_w\overline{\chi_{l_w}(z_{a,w})}$。与按类计重得到的 $M_s\sum_c S_V(c)$ 比较，并除去正数 $M_s$，再除去 $v$。可取共同值为 $v^{-1}\sum_{a\in A}C_a\prod_w\overline{\chi_{l_w}(z_{a,w})}$，这一表达式与 $s,V,b$ 无关。 [Lean 源码](/?file=src%2FLib%2FLocalGL%2FTraceFormula%2FTraceComparison.lean&view=source&end=283#L195)
