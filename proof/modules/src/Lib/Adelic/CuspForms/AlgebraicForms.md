# 定号酉群的标量形式、代数形式及类积分

令 $V$ 为标准正定空间，$G_\infty$ 为紧的无穷位群，$K_f$ 为标准有限整层。对权 $(\kappa,e)$ 写 $\rho$ 为无穷位的共轭 Weyl 表示，$v^+$ 为参数 $l$ 的最高向量。用最高向量取标量矩阵系数，再用紧群平均恢复代数形式。 [Weyl 矩阵系数与 Schur 正交](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean#l94-schur_orthogonality)

重建时的维数因子，等于各无穷位的形式度之积。 [形式度为何等于维数](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FWeightParameter.lean#l71-ishcparamprod_formaldegree)

### L17 isStd_signedSpace

符号全部为 $1$ 时，符号标准空间的标架在每个坐标选择单位元。因此符号为正且标架为 $I$，满足标准空间的两个条件。 [Lean 源码 · 展开符号标准空间的对角标架](/?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean&view=source#L17)

### L21 Space.algFormCoeff_algFormRep

设 $g=(x,g_f)$。代数形式右平移 $a$ 时，有限评价变为 $\phi(g_fa)$，无穷位系数仍由 $x^{-1}$ 作用。这正是把原系数函数的输入右乘 $(1,a)$。 [Lean 源码 · 比较有限平移前后的评价](/?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean&view=source&end=22#L21)

### L28 Space.integral_eq_classIntegral_of_isLevel

设 $F$ 自守，且 $K\le K_f$ 为给定开层。令 $\bar F(g_f)=\int_{G_\infty}F(x,g_f)\,dx$。将固定 $F$ 的一个有限开子群与 $K$ 相交，得到也固定 $\bar F$ 的开层 $J\le K$。对 $J$ 应用定号商的类和分解，得

$$
\int_{[G]}F=\frac{\operatorname{classSum}_{\Gamma_f,J}(\bar F)}{[K_f:J]}.
$$

类和对每个双陪集带有有限稳定子阶数的倒数。按体积 $\operatorname{vol}(K)=1$ 取类平均时，同一个类和除以 $[K:J]$。利用 $[K_f:J]=[K_f:K][K:J]$，得到原商积分等于该类平均再乘 $[K_f:K]^{-1}$。 [Lean 源码 · 取共同光滑层并用相对指数乘法换算体积](/?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean&view=source&end=34#L26) · [定号商的类和分解](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FRealConvolution.lean#l29-spaceintegral_quotmeasure_eq_classsum)

### L42 Space.isAutomorphic_algFormCoeff

代数形式 $\phi$ 的右稳定子开，所以 $\phi(g_f)$ 局部常值。$\ell(\rho(x^{-1})\phi(g_f))$ 因此连续，并保留同一个有限开层。若 $\gamma$ 为有理点，代数形式的变换律是 $\phi(\gamma_f g_f)=\rho(\gamma_\infty)\phi(g_f)$。由于 $(\gamma_\infty x)^{-1}=x^{-1}\gamma_\infty^{-1}$，变换后的无穷作用恰好消去 $\rho(\gamma_\infty)$，所以系数函数有理左不变。 [Lean 源码 · 由代数形式的光滑性和有理协变性得到自守性](/?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean&view=source&end=47#L39)

### L49 Space.star_ofAlgForm

对 $\langle v^+,\rho(x^{-1})\phi(g_f)\rangle$ 取共轭，先交换 Gram 配对的两个变量。再用 $\rho(x)$ 保持 Gram 型，得到

$$
\overline{F_\phi(x,g_f)}=\langle\phi(g_f),\rho(x)v^+\rangle.
$$

[Lean 源码 · 用共轭对称性和紧酉作用的 Gram 不变性](/?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean&view=source&end=51#L49)

### L58 Space.integral_mul_eq_classIntegral

设 $\Phi(x,g_f)=L_{g_f}(\rho(x)v^+)$ 自守，且 $l$ 给出所需的 Harish–Chandra 权。乘积 $\Phi F_\phi$ 也自守，可用 L28。固定 $g_f$，用 Schur 正交在无穷位平均，其中 $a=c=v^+$，$b=\phi(g_f)$，$f=L_{g_f}$。因 $\langle v^+,v^+\rangle=1$，平均得到 $D^{-1}L_{g_f}(\phi(g_f))$，其中 $D$ 是权空间维数。故整体积分为

$$
\frac{1}{D[K_f:K]}\,
\operatorname{classIntegral}_{\Gamma_f,K}
\bigl(g_f\mapsto L_{g_f}(\phi(g_f))\bigr).
$$

[Lean 源码 · 先分离无穷位，再以 Schur 正交计算该平均](/?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean&view=source&end=62#L55)

### L64 Space.isForm_ofAlgForm

系数函数 $F_\phi$ 由 L42 自守，所以在定号紧商上有界。参数条件将类型核写成

$$
e_l(z)=D\,\langle v^+,\rho(z)v^+\rangle,
$$

因为形式度的乘积等于 $D$，且离散级数系数的共轭给出最高向量系数。在 $(x,g_f)$ 处的右卷积，由 $\rho((xz)^{-1})=\rho(z^{-1})\rho(x^{-1})$，变成

$$
D\int_{G_\infty}\langle v^+,\rho(z)v^+\rangle
\,\langle v^+,\rho(z^{-1})\rho(x^{-1})\phi(g_f)\rangle\,dz.
$$

Schur 正交和 $\|v^+\|^2=1$ 使它等于 $F_\phi(x,g_f)$。自守性、有界性和类型核固定条件合起来，给出所要求的形式。 [Lean 源码 · 以最高向量系数和形式度计算类型卷积](/?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean&view=source&end=67#L64) · [类型系数与形式度的两个公式](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FWeightParameter.lean#l61-ishcparamgramform_conjweylrep_eq_dscoeff "从这组定义或引理的第一条中文小节开始")

### L71 Space.toAlgForm

由 L64，从代数形式取最高向量系数给出到标量形式的线性映射。若所得函数为零，则对每个 $g_f$，$\langle v^+,\rho(x^{-1})\phi(g_f)\rangle$ 对所有 $x$ 为零。最高向量在紧群下的轨道张成权空间，由 Gram 配对的非退化性，$\phi(g_f)=0$，所以映射单射。

反过来，对给定类型的标量形式 $F$，定义

$$
\phi_F(g_f)=D\int_{G_\infty}F(x,g_f)\,\rho(x)v^+\,dx.
$$

该积分保持 $F$ 的有限右层。对有理 $\gamma$，$F(x,\gamma_f g_f)=F(\gamma_\infty^{-1}x,g_f)$。换元 $x=\gamma_\infty z$ 并提出 $\rho(\gamma_\infty)$，得到 $\phi_F(\gamma_f g_f)=\rho(\gamma_\infty)\phi_F(g_f)$，因此 $\phi_F$ 是代数形式。 [Lean 源码 · 用最高向量的循环性证明单射，并构造积分原像](/?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean&view=source&end=80#L69) · [最高向量的循环性引理](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FWeightParameter.lean#l32-highestvector_cyclic)

再取 $\phi_F$ 的最高向量系数。将 $z$ 代为 $xt$，所得

$$
\langle v^+,\rho(x^{-1})\phi_F(g_f)\rangle
=D\int_{G_\infty}F(xt,g_f)\langle v^+,\rho(t)v^+\rangle\,dt
=(R(e_l)F)(x,g_f).
$$

按类型条件，最后一项等于 $F$。因此原映射满射，取其线性逆即为 $\operatorname{toAlgForm}$。 [Lean 源码 · 通过类型核卷积验证积分原像](/?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean&view=source&end=85#L80)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean&view=source&end=85#L71)

### L87 Space.ofAlgForm_toAlgForm

L71 的线性同构按定义是取最高向量系数的逆。因此对 $F$ 先取代数形式、再取其最高向量系数，恢复 $F$。 [Lean 源码 · 应用线性同构的逆恒等式](/?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean&view=source#L87)

### L91 Space.toAlgForm_formRep

L21 说明取最高向量系数与有限群右平移交换。因为该映射是双射，其逆也与右平移交换，所以先转成代数形式再右平移等于先平移标量形式再转成代数形式。 [Lean 源码 · 将右平移等式沿线性同构转回](/?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean&view=source&end=93#L89)

### L99 Space.algFormEquiv

由 L91，对每个 $k\in K$，等变同构将被 $k$ 固定的向量送到被 $k$ 固定的向量，其逆也如此。对所有 $k\in K$ 同时施加条件，便把原同构限制到两个 $K$ 固定空间之间。 [Lean 源码 · 将表示同构限制到对应的层空间](/?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean&view=source&end=100#L97)

### L105 isSphericalWith_toAlgForm_iff

球面性要求局部紧子群固定，同时 Hecke 多项式对该向量按给定多项式作用。L91 及同构的单射性把固定条件在两个形式空间间双向传递。由于每个局部 Hecke 项是有限陪集作用的线性组合，同一等变性也传递多项式特征条件。因此代数形式与原标量形式在 $w$ 的球面条件等价。 [Lean 源码 · 沿代数形式同构传递 Hecke 多项式和固定性](/?file=src%2FLib%2FAdelic%2FCuspForms%2FAlgebraicForms.lean&view=source&end=108#L102)
