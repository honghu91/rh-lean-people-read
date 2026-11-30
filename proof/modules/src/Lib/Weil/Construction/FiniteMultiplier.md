# 有限 Weil 乘子、格交体积与指数

令 $\Lambda=\widehat{\mathcal O}_E^{\,n}$。对有限阿代尔矩阵 $g$，构造一个生成 $\Lambda\cap g^{-1}\Lambda$ 的可逆矩阵 $u$，再由 $\det u$ 定义有限 Weil 乘子。行列式控制格交的 Haar 体积，分裂特征标则给出乘子的相位。 [饱和矩阵和有限乘子的定义](#l83-glmultiplier)

## 饱和矩阵

### L20 Sat

设 $S$ 是环 $B$ 的子环，$g,u\in B^\times$。条件 $\operatorname{Sat}(S,g,u)$ 要求 $u,gu\in S$，且有 $l,m\in S$ 使 $u^{-1}=l+mg$。对矩阵环，前两项给出 $u\Lambda\subseteq\Lambda\cap g^{-1}\Lambda$。若 $x,gx\in\Lambda$，最后一项给出 $u^{-1}x=lx+m(gx)\in\Lambda$，故有反向包含。于是 $u\Lambda=\Lambda\cap g^{-1}\Lambda$。 [Lean 源码 · 饱和条件及其对格交的含义](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=25#L18)

### L25 Sat.inv_mul_mem

若 $x,gx\in S$，用饱和恒等式得 $u^{-1}x=lx+m(gx)$。因为 $l,m\in S$ 且 $S$ 对加法、乘法封闭，故 $u^{-1}x\in S$。 [Lean 源码 · 由饱和恒等式推出整性](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source#L25)

### L27 Sat.map_of_le_comap

若环同态 $F:B\to B'$ 把 $S$ 送进 $S'$，则 $F(u),F(gu)$ 均在 $S'$，且 $F(u)^{-1}=F(l)+F(m)F(g)$，其中 $F(l),F(m)\in S'$。所以饱和条件在取像后仍成立。 [Lean 源码 · 将整性和恒等式一起经环同态传递](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=28#L27)

### L30 Sat.of_mem

若 $g\in S$，取 $u=1$、$l=1$、$m=0$。则 $u,gu\in S$，且 $u^{-1}=1=l+mg$，所以恒等矩阵已满足饱和条件。 [Lean 源码 · 用单位元作为饱和元素](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source#L30)

### L37 mem_subring_matrix_iff

$S$ 的矩阵子环按定义由每个矩阵元都在 $S$ 中的矩阵组成，故成员条件就是所有 $i,j$ 都满足 $x_{ij}\in S$。 [Lean 源码 · 矩阵子环的逐项定义](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source#L37)

### L39 ideleAbs_locFullIdele

令全 idèle 只在有限位点 $w$ 取 $x$，其余有限位点和无穷位点均取 $1$。全局模是各局部模的乘积，只有 $w$ 的因子留下，故全局模等于 $|x|_w$。 [Lean 源码 · 全 idèle 的模化为唯一的局部因子](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source#L39)

### L45 Sat.exists_saturating

取块列 $X=\binom{1}{g}$。它有左逆 $(1,0)$。对有限阿代尔的赋值对应用整本原矩阵引理，得到可逆 $u$，使 $Xu=\binom{u}{gu}$ 整，且有整左逆 $(l,m)$。左逆等式为 $lu+mgu=1$，右乘 $u^{-1}$ 即得 $u^{-1}=l+mg$。因此 $u$ 满足饱和条件。 [引用引理 · 有左逆的块列可调整为整本原矩阵](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean#l74-isvaluationpairexists_isprimitivematrix_mul) · [Lean 源码 · 实例化块列并分拆整左逆](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=48#L43)

### L52 saturatingElem

对每个可逆矩阵 $g$，从以上存在定理选取一个 $u$，并保留它满足饱和条件的证明。后文的局部行列式比较说明最终乘子与这个选取无关。 [Lean 源码 · 从存在定理选出饱和矩阵](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=52#L50)

### L54 Sat.map_evalAt

在有限位点 $w$ 取矩阵的分量，是一个将 $\widehat{\mathcal O}_E$ 送入 $\mathcal O_w$ 的环同态。由饱和条件在环同态下保持，得到局部矩阵 $b_w,u_w$ 的饱和关系。 [Lean 源码 · 以局部求值实例化饱和条件的传递公式](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=55#L54)

## 归一化有限特征标

### L71 chiAdelic

对全 idèle $x$ 定义 $\chi(x)=\upsilon(x)/\sqrt{|x|_{\mathbb A}}$。模 $|x|_{\mathbb A}$ 正且乘法性成立，开方和取倒数仍保持乘积。再乘分裂特征标 $\upsilon$ 得复数乘法幺半群中的同态。 [Lean 源码 · 除以全局模的正平方根](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=72#L69)

### L76 chiFin

将有限 idèle $x$ 的各无穷分量补为 $1$ 再应用 $\chi$，定义其有限版本 $\chi_f$。两步都是乘法映射。 [Lean 源码 · 用有限 idèle 嵌入取限制](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=76#L74)

### L78 chiFin_congr

对有限 idèle $x$，令 $\tilde x$ 为加上无穷分量 $1$ 的全 idèle。定义

$$
\chi_f(x)=\upsilon(\tilde x)|\tilde x|_{\mathbb A}^{-1/2}.
$$

若 $x,y$ 在各有限位点的赋值相等，则 $x/y$ 处处为单位。相应的全 idèle $\tilde x/\tilde y$ 无穷分量为 $1$，所以分裂特征标的相位条件给出 $\upsilon(\tilde x/\tilde y)=1$。同样，各局部绝对值在 $x/y$ 上是 $1$，故阿代尔模也为 $1$。由乘法性 $\chi_f(x)/\chi_f(y)=1$，即 $\chi_f(x)=\chi_f(y)$。 [数学证明 · 分裂特征标的相位分解](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean#l91-upsilon_eq_prod_mul_of_v_eq) · [Lean 源码 · 归一化有限特征标及赋值不变性](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=79#L69)

### L83 glMultiplier

对有限阿代尔可逆矩阵 $g$，令 $u$ 为选出的饱和矩阵，满足 $u\Lambda=\Lambda\cap g^{-1}\Lambda$。定义 $\Delta_f(g)=\chi_f(\det u)$。后续的局部行列式赋值比较保证这个数由格交决定。 [饱和矩阵的构造](#l45-satexists_saturating) · [Lean 源码 · 将归一化特征标应用于行列式](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=83#L81)

## 矩阵乘子的运算

### L89 Sat.v_det_saturatingElem

设 $u$ 是全局选出的饱和矩阵，$y$ 是 $b_w$ 的任一局部饱和矩阵。于是 $u_w$ 与 $y$ 都把 $\mathcal O_w^n$ 映为同一个格交。故 $u_w^{-1}y$ 与 $y^{-1}u_w$ 都整，即 $u_w^{-1}y\in\mathrm{GL}_n(\mathcal O_w)$。其行列式是局部单位，所以 $\det u_w$ 与 $\det y$ 的赋值相同。 [Lean 源码 · 两个饱和基的转换矩阵为整可逆矩阵](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=92#L86)

### L96 Sat.glMultiplier_eq

定义 $\Delta_f(b)=\chi_f(\det u)$，其中 $u$ 是选出的饱和矩阵。对任意另一饱和矩阵 $y$，逐位点比较得到 $\det y$ 与 $\det u$ 的赋值一致。由 $\chi_f$ 只依赖赋值，$\Delta_f(b)=\chi_f(\det y)$。 [Lean 源码 · 用每个有限位点的行列式赋值替换所选矩阵](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=97#L94)

### L100 glMultiplier_inv

若 $u$ 对 $g$ 饱和，则 $gu$ 对 $g^{-1}$ 饱和。两条整性条件来自 $gu$ 和 $u$ 的整性，而

$$
(gu)^{-1}=u^{-1}g^{-1}=(l+mg)g^{-1}=m+l g^{-1}.
$$

因此 $\Delta_f(g^{-1})=\chi_f(\det(gu))=\chi_f(\det g)\Delta_f(g)$。 [Lean 源码 · 为逆矩阵取饱和矩阵 $gu$ 并计算行列式](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=102#L99)

### L104 glMultiplier_mul_of_mem

设 $k,k'$ 都整可逆。若 $u$ 对 $g$ 饱和，取 $u'=k'^{-1}u$。$u'$ 整，且 $(kgk')u'=kgu$ 整。由

$$
(u')^{-1}=u^{-1}k'=lk'+(mk^{-1})(kgk')
$$

得到 $u'$ 对 $kgk'$ 饱和。$\det k'^{-1}$ 处处为单位，故 $\chi_f(\det k'^{-1})=1$。于是 $\Delta_f(kgk')=\chi_f(\det u')=\Delta_f(g)$。 [Lean 源码 · 构造两侧整变换后的饱和矩阵](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=108#L104)

### L110 Sat.glMultiplier_transpose

Smith 标准形的转置引理给出某个整可逆 $k$，满足 $b^{\mathsf T}=(k^{\mathsf T})^{-1}bk$。所以两侧整变换不改变乘子，得到 $\Delta_f(b^{\mathsf T})=\Delta_f(b)=\chi_f(\det u)$，其中 $u$ 可以是 $b$ 的任一饱和矩阵。 [引用引理 · 转置与原矩阵处于同一整双陪集](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean#l117-exists_invtransposegl_inv_eq) · [Lean 源码 · 用整双陪集不变性比较转置](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=112#L110)

### L116 glMultiplier_star

CM 共轭保持有限整阿代尔，所以 $u$ 对 $b$ 饱和时，$\bar u$ 对 $\bar b$ 饱和。转置不改变乘子，故 $\Delta_f(b^*)=\chi_f(\overline{\det u})$，其中 $b^*=\bar b^{\mathsf T}$。全局模在共轭下不变，且 $\upsilon(\bar x)=\upsilon(x)^{-1}=\overline{\upsilon(x)}$。故 $\chi_f(\bar x)=\overline{\chi_f(x)}$，得到 $\Delta_f(b^*)=\overline{\Delta_f(b)}$。 [Lean 源码 · 分开使用共轭和转置两条关系](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=119#L114)

### L123 glMultiplier_mul

假设每个有限位点 $w$ 上，$b_w$、$b'_w$ 至少一个是单位矩阵。在该位点，乘积 $bb'$ 的分量等于另一个矩阵，而单位矩阵可取单位饱和矩阵。由局部行列式比较，$(bb')$ 的饱和行列式阶数等于 $b,b'$ 的饱和行列式阶数之和。于是对全局饱和行列式应用 $\chi_f$ 的赋值不变性和乘法性，得到 $\Delta_f(bb')=\Delta_f(b)\Delta_f(b')$。 [Lean 源码 · 按每个位点哪一个矩阵为单位来比较行列式](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=126#L121)

### L131 glMultiplier_fromBlocks

对块对角矩阵 $g\oplus g'$，分别取饱和矩阵 $u,u'$，并取 $u\oplus u'$。两个块各自满足整性和逆的分解式，因此把分解式作块对角直和，得到整个矩阵的饱和条件。若原矩阵还经同一双射重新编号行和列，则将所有证据一起重新编号，行列式保持不变。于是

$$
\Delta_f(g\oplus g')=\chi_f(\det u\det u')=\Delta_f(g)\Delta_f(g').
$$

[Lean 源码 · 构造块对角饱和矩阵并计算积行列式](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=136#L128)

### L140 glMultiplier_star_inv_mul

将逆公式再取共轭转置，得到 $\Delta_f((b^{-1})^*)=\overline{\chi_f(\det b)}\,\overline{\Delta_f(b)}$。乘以 $\Delta_f(b)$ 即得

$$
\Delta_f((b^{-1})^*)\Delta_f(b)=|\Delta_f(b)|^2\,\overline{\chi_f(\det b)} .
$$

[Lean 源码 · 合并逆公式和共轭转置公式](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=141#L138)

### L146 glMultiplier_eq_pow_of_local

设 $b$ 只在 $w$ 的分量可以不等于单位，且 $y$ 是 $b_w$ 的局部饱和矩阵。$y$ 的矩阵元整，且 $y$ 在 $E_w$ 上可逆，所以 $e=\operatorname{ord}_w(\det y)$ 是非负整数。局部比较表明，全局饱和行列式在 $w$ 的阶是 $e$，在其他位点的阶是零。因此可把它替换为仅在 $w$ 取 $\varpi_w^e$ 的 idèle。由于 $|\varpi_w|_w=q_w^{-1}$，得到

$$
\Delta_f(b)=\bigl(\upsilon_w(\varpi_w)\sqrt{q_w}\bigr)^e .
$$

[Lean 源码 · 按赋值替换为单个位点的均匀化元幂](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=152#L143)

## 格交体积和酉矩阵的乘子

### L156 latticeMeasure_inter_eq_glMultiplier

令 $\mu$ 是 $\mu(\Lambda)=1$ 的加性 Haar 测度。取 $g$ 的饱和矩阵 $u$。饱和条件给出 $\Lambda\cap g^{-1}\Lambda=u\Lambda$。线性变换 $u$ 对集合体积的缩放因子是有限阿代尔模 $|\det u|_f$。因为 $\upsilon$ 的值在单位圆上，$\Delta_f(g)=\chi_f(\det u)$ 满足 $|\Delta_f(g)|^2=|\det u|_f^{-1}$。合并得到

$$
\mu(\Lambda\cap g^{-1}\Lambda)=\mu(u\Lambda)=|\det u|_f=|\Delta_f(g)|^{-2}.
$$

[引用引理 · 加性 Haar 测度的行列式缩放](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean#l66-map_mulvec_haar_finadele) · [Lean 源码 · 识别格交为饱和矩阵的像并计算体积](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=163#L154)

### L169 finMultiplier

将有限阿代尔酉群元素 $g$ 忘掉保持 Hermite 型的证明，只取其底层可逆矩阵。有限 Weil 乘子就是对这个矩阵应用 $\Delta_f$。 [Lean 源码 · 将一般线性群上的定义限制到酉群](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=169#L167)

### L172 finMultiplier_inv

有限阿代尔酉群上的乘子就是底层矩阵的 $\Delta_f$。酉条件给出 $g^{-1}=g^*$，由共轭转置公式得 $\Delta_f(g^{-1})=\overline{\Delta_f(g)}$。 [Lean 源码 · 用酉条件将逆化为共轭转置](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=173#L167)

### L175 finMultiplier_eq_one_of_mem

若 $k$ 保持标准整格并在整层子群中，则其矩阵整。可取饱和矩阵 $1$，所以 $\Delta_f(k)=\chi_f(1)=1$。 [Lean 源码 · 对整矩阵用单位饱和矩阵](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=176#L175)

### L178 finMultiplier_ne_zero

选择的饱和矩阵可逆，其行列式是有限 idèle。由于 $\chi_f$ 是乘法同态，$\chi_f(\det u)\chi_f((\det u)^{-1})=1$，故 $\Delta_f(g)=\chi_f(\det u)\ne0$。 [Lean 源码 · 将有限特征标的取值视为复单位](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source#L178)

### L181 norm_finMultiplier_sq

$\Lambda\cap g^{-1}\Lambda$ 是紧格 $\Lambda$ 的开子群，所以指数有限。$\Lambda$ 是它的有限个陪集的不交并，平移不变性使各陪集体积相等。用 $\mu(\Lambda)=1$ 得

$$
\mu(\Lambda\cap g^{-1}\Lambda)=[\Lambda:\Lambda\cap g^{-1}\Lambda]^{-1}.
$$

与行列式给出的格交体积比较，再取倒数，得到 $|\Delta_f(g)|^2=[\Lambda:\Lambda\cap g^{-1}\Lambda]$。 [引用引理 · 归一化 Haar 测度下的格交体积与相对指数](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean#l167-measure_inter_eq_inv_relindex) · [Lean 源码 · 将两种体积表达式取倒数](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=185#L180)

### L189 upsilon_mul_finMultiplier

对酉矩阵 $g$，两个逆公式给出 $\chi_f(\det g)\Delta_f(g)=\overline{\Delta_f(g)}$。取绝对值，因 $\Delta_f(g)\ne0$ 得 $|\chi_f(\det g)|=1$。而 $\chi_f$ 中 $\upsilon$ 本身的模为 $1$，剩下的正实因子 $|\det g|_f^{-1/2}$ 因此为 $1$。代回得到 $\upsilon(\det g)\Delta_f(g)=\overline{\Delta_f(g)}$。 [Lean 源码 · 先由绝对值消去归一化因子，再比较相位](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=191#L187)

### L195 finMultiplier_eq_of_supportedOn

设 $S\cap\bar S=\varnothing$，且 $g$ 在 $S\cup\bar S$ 外处处为单位矩阵。令 $a$ 在 $S$ 上取 $g$ 的分量，其余取单位。由酉条件，在 $\bar S$ 的分量由 $S$ 上的逆共轭转置确定，故逐位点有 $g=a(a^{-1})^*$。这两个因子的支撑不交，故先用分离位点的乘法公式，再用逆共轭转置公式，得到

$$
\Delta_f(g)=|\Delta_f(a)|^2\,\overline{\chi_f(\det a)} .
$$

[Lean 源码 · 按 $S$、$\bar S$ 和其余位点验证分解，再应用乘子公式](/?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean&view=source&end=200#L193)
