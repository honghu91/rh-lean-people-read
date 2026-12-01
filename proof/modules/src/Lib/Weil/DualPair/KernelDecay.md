# 短各向同性向量与 theta 核的衰减

设 $S,T$ 是 Hermitian 空间，标架为 $X_S,X_T$。阿代尔标准型在无穷位带坐标签名，在有限位为单位型。有限局部函数 $\Psi$ 只依赖与共轭位置集不交的 $P$ 上的坐标。以下先用有限字符消去适当的平均，再用短向量控制无穷端所余的小位移。 [定义 · 阿代尔标准型](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l126-stdform) · [数学证明 · 阿代尔 Heisenberg 字符](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FAdelicHeisenberg.lean#l20-adelicheis)

### L20 Space.coordMatrix

有理矩阵 $c$ 逐项嵌入阿代尔后，先以 $X_S^{-1}$ 进入标准坐标，再以 $g^{-1}$ 进入平移后的坐标。记结果为 $c'=g^{-1}X_S^{-1}c$。 [Lean 源码 · 定义随群元移动的有理矩阵坐标](/?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean&view=source&end=20#L18)

### L27 Space.mul_coordMatrix_ne_zero

设 $c\ne0$，$X$ 是可逆阿代尔矩阵，且有限矩阵 $M$ 经环同态 $\phi$ 映入非零环后有左逆。若 $X_f^*M c'_f=0$，先逐项应用 $\phi$。$X_f^*$ 的像仍可逆，$M$ 的像可用所给左逆约去，于是 $c'_f$ 的像为零。再乘回 $g$ 和标架的像，得到 $c$ 的有理分量经 $E\to R$ 映成零。这个复合是从域到非零环的保单位同态，故单射，矛盾。 [Lean 源码 · 在目标环依次消去有限左逆与阿代尔标架](/?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean&view=source&end=32#L24)

### L34 Space.coordMatrix_mul_ne_zero

设 $M$ 的像的转置有左逆。若 $(c'_f)^*M X_f=0$，取共轭转置，得到 $X_f^*M^*c'_f=0$。对 $M^*$ 使用环同态 $\phi\circ\operatorname{conj}$，其像正是 $\phi(M)^{\mathsf T}$，所以有左逆。L27 给出矛盾，得到原次序的乘积非零。 [Lean 源码 · 取共轭转置并把共轭吸收到环同态中](/?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean&view=source&end=37#L34)

### L41 Space.exists_short_isotropic

设 $H=\operatorname{ht}_S(g)>2$。平移后格的截断首极小值为 $\lambda_1=1/H$，且 $2\lambda_1<1$。按首极小值的定义，球半径取 $2\lambda_1$ 时已有非零格向量 $x$。它的无穷坐标范数至多 $2/H<1$。因格坐标有限处整，$x$ 与自身的 Hermitian 配对满足整性。无穷范数乘积小于 $1$，应用短向量配对消失引理，得 $x^*J_Sx=0$。将 $x$ 看成一列矩阵就是结论。 [数学证明 · 整格中两短向量的配对为零](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean#l65-form_eq_zero_of_norm_mul_lt_one) · [Lean 源码 · 由高度选择短向量并证明各向同性](/?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean&view=source&end=47#L39)

### L52 apply_vecAtPoint

对有理位移 $\gamma'=X_S^{-1}\gamma$，theta 求值的准周期关系为 $\beta(\gamma',x)\widetilde f(\gamma'+x)=\widetilde f(x)$。令 $x=0$，双字符因子为 $1$，故 $\widetilde f(\gamma')=\widetilde f(0)$。 [数学证明 · 有理位移的准周期性](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l175-spaceapply_vecatpoint_add) · [Lean 源码 · 在零点应用有理准周期公式](/?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean&view=source&end=53#L52)

### L60 name_eq_zero_of_invariant

设连续线性泛函 $\ell$ 对所有形如 $XzY^*\varepsilon_S$ 的 Heisenberg 位移不变。又设只要 $\Psi(y)\ne0$，有限乘积 $X_f^*(\operatorname{mat}y)Y_f$ 非零。固定这样的 $y$，选该乘积的一个非零 $(i,j)$ 项 $a$。若 $K$ 是 $X$ 的第 $i$ 列乘 $Y$ 的第 $j$ 列共轭转置的有限矩阵，则 $a=K^*\cdot y$，其中右侧按向量化作配对。 [Lean 源码 · 将有限非零乘积的一个矩阵项写成字符配对](/?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean&view=source&end=66#L57)

由于 $a$ 非零，可取有限阿代尔 $u$ 使 $ua$ 不整。整格的字符自对偶性再给出整 $v$ 使 $\psi_0(uv a)\ne1$。映射 $y'\mapsto\psi_0(uv K^*\cdot y')$ 局部常值，故在 $y$ 的某个邻域恒等于这个非平凡值 $\lambda$。

现在取任意一个 $P$ 陪集指标，其所有 $P$ 投影都在此邻域。仅在 $\bar P$ 处的归一化有限方向 $\overline{uv}\,e_{\bar P}K$ 作用在 Schrödinger 模型上，只把该指标乘上 $\lambda$。这个方向对应于在 $z$ 的 $(i,j)$ 位置填入纯有限参数 $\alpha\,e_{\bar P}\overline{uv}$，因为有限标准型为单位型。于是 $\ell$ 的位移不变性使这个陪集的数据值等于其 $\lambda$ 倍。$\lambda\ne1$，所以该数据值为零。 [数学证明 · 标准整格的字符自对偶](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean#l43-forall_psi₀_mul_eq_one_iff) · [数学证明 · 共轭支撑的 Schrödinger 位移是调制](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean#l207-isschwartzbruhatschrodingeract_star) · [Lean 源码 · 以非平凡相位消去每个局部陪集数据](/?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean&view=source&end=72#L66)

对每个非零点都可如此选邻域。Schwartz–Bruhat 的陪集张成准则于是将 $\Psi$ 分解到同样被 $\ell$ 消去的子空间。由线性得 $\ell(\operatorname{name}_P(\Psi)f)=0$。 [数学证明 · 用支撑附近的整格陪集判定子空间成员关系](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean#l151-isschwartzbruhatmem_of_cosets)

[Lean 源码](/?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean&view=source&end=72#L60)

### L80 exists_norm_name_le

设 $f_0$ 属于有限部分，置 $f_P=\operatorname{name}_P(\Psi)f_0$。固定群元 $g,h$，记 $L=\ell\circ\omega_{a,b}(g,h)$，假设 $\|L\|\le Y(\rho H)^A$，其中 $\rho\ge1,H>0$。取实 Fock 泛函 $J(v)=L(I(v,f_P))$，其中 $I$ 是无穷积分作用。积分算子的范数界给出 $\|J\|\le C_0(\rho H)^A$。要用小位移引理在阶数 $N+A$ 控制 $J$，取半径 $t=C_1\rho/H$，其中 $C_1\ge2$。只在 $t<1$ 时需要验证小位移条件，此时 $H>2$，所以适用假设给出的短矩阵 $d,c$。 [数学证明 · 小位移界推出任意阶矩估计](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean#l19-exists_enorm_le_mul_weightednorm_of_sub) · [Lean 源码 · 选取缩小半径并归约到 Fock 泛函的差分估计](/?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean&view=source&end=99#L74)

记 $d',c'$ 为随群元移动后的标准坐标，置 $K(z)=d' z(c')^*\varepsilon_S$。至少有一个矩阵 $d,c$ 的列所张成的空间完全各向同性，所以 $K$ 的像在 Hom 形式下也完全各向同性，$K(z)$ 与 $K(w)$ 的 Heisenberg 因子为 $1$。因此 $z\mapsto\varrho(K(z))$ 满足加法作用律。由 Weil 协变性，有理参数 $z$ 的位移经 $\omega_{a,b}(g,h)$ 共轭成为假设中的有理方向。于是 $z\mapsto L(\varrho(K(z))f)$ 对有理矩阵周期，可在紧商上取 Haar 平均。 [Lean 源码 · 用全各向同性和有理不变性建立商周期函数](/?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean&view=source&end=108#L100)

在有限非零条件成立的一支，平均泛函

$$
\bar L(f)=\operatorname{mean}_{z\bmod M_{p,q}(E)}L(\varrho(K(z))f)
$$

对所有 $\varrho(K(z))$ 不变，因为紧商平均平移不变。它连续，由 Heisenberg 等距性控制其算子范数。L60 给出 $\bar L$ 消去 $\operatorname{name}_P(\Psi)$ 的像。因实积分与有限替换交换，特别消去 $I(v,f_P)$。因此只要所有 $z$ 的差 $L(f)-L(\varrho(K(z))f)$ 绝对值至多 $B$，对 $f=I(v,f_P)$ 取平均就有 $|L(f)|\le B$。另一支假设直接给相同的差分推论。 [数学证明 · 商平均平移不变](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPeriodicMean.lean#l54-quotmean_translate) · [Lean 源码 · 用不变平均的零值把任意位移差转成系数界](/?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean&view=source&end=116#L109)

接着把任意 $z$ 的差化为半径 $t$ 内的实位移差。$f_P$ 在有限部分，故存在一个有限位移的零点邻域固定 $f_P$。由有限整格的紧性和整数缩放引理，选正整数 $m$，使 $m\alpha^{-1}\widehat{\mathcal O}_E^{n'n}$ 包含在该邻域中。将 $z/m$ 减去有理矩阵，选入无穷坐标统一有界、有限坐标整的基本域，记代表为 $z_0$。商周期性允许用 $m z_0$ 代替 $z$。

因为 $d',c'$ 的有限坐标整，$K(m z_0)$ 的归一化有限位移位于所选邻域，因而固定 $f_P$。实有限两部分正交，剩下的实位移可移到 $I(v,f_P)$ 的 $v$ 因子。其 Fock 坐标逐项由 $m$、基本域半径、固定尺度和短列范数的乘积控制。假设短列乘积至多 $2Z\rho/H$，故统一选定 $C_1$ 后，实位移范数至多 $C_1\rho/H=t$。于是对所有半径 $t$ 内实位移的差界，蕴含上面所需的全部阿代尔参数差界。 [数学证明 · 有理阿代尔格的有界基本域](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean#l104-exists_hasfunddomain_toadele) · [数学证明 · 有限部分的局部常值位移](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFinitePart.lean#l36-spaceislocallyconstant_rho_finvec) · [Lean 源码 · 用有理周期和有限稳定子留下受短列控制的无穷位移](/?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean&view=source&end=132#L117)

小位移引理遂给 $|J(v)|\le C_2(\rho H)^A t^{N+A}M_{N+A}(v)$，其中 $M_{N+A}(v)$ 是有限加权矩。代入 $t=C_1\rho/H$ 并乘 $H^N$，所有 $H$ 次幂消去，得到 $|J(v)|H^N\le C M_{N+A}(v)\rho^{N+2A}$。 [Lean 源码 · 合并小位移半径、适度增长和矩界](/?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean&view=source&end=98#L94)

[Lean 源码](/?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean&view=source&end=132#L80)

### L141 pairTheta_decay_of_onto

设 $\Psi$ 的非零矩阵经固定有限环同态后有右逆，即其转置有左逆。取 $H=\operatorname{ht}_T(h)$、$\rho=\operatorname{ht}_S(g)$，用 theta 核的适度增长给出 L80 的算子界。若 $H>2$，在目标格选短非零各向同性列 $d$，范数至多 $2/H$。在源格选有理基 $c$，每列范数由常数乘 $\rho$ 控制。两者满足短列乘积界，而 theta 泛函的有理平移不变性给出关于 $c$ 的不变条件。

源的移动坐标 $c'$ 是可逆矩阵。对非零点的有限矩阵，应用 L34，以该可逆矩阵及目标短列为两个因子，给出 $(d'_f)^*(\operatorname{mat}y)c'_f\ne0$。所以 L80 适用。取 $M=N+A$、$B=N+2A$，得到当 $M$ 阶矩有限时，

$$
|\theta_{a,b}(I(v,\operatorname{name}_P(\Psi)e))(g,h)|\,\operatorname{ht}_T(h)^N
\le C M_M(v)\operatorname{ht}_S(g)^B .
$$

[数学证明 · 从首极小值控制有理基各列](/proof/notes?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean#l126-spaceexists_short_basis_matrix) · [Lean 源码 · 以右可逆支撑满足有限非零条件并取得目标端衰减](/?file=src%2FLib%2FWeil%2FDualPair%2FKernelDecay.lean&view=source&end=148#L136)
