# 有限环上的方块关系与 Fourier 变换

两条 theta 路线的比较给出 $L,L'$ 在相配数据上的求和关系。本节把它化成矩阵块上的显式公式，计算给数据增加一个块时出现的群阶和高斯和因子。[两条路线如何给出方块关系](/proof/notes?file=src%2FNew%2FExchange%2FOneSquare.lean#l59-one_square)

[相配块数据的构造](/proof/notes?file=src%2FNew%2FExchange%2FBlockPartners.lean#l94-partner_block)

### L29 isForm_neg_iff_and_integral_neg

设两个 Hermitian 空间的符号相反，且自然酉群识别 $g\mapsto g^-$ 匹配它们的有理点。取负时，符号型紧子群通过同样的群同构匹配，Haar 测度也沿同构对应。将型核、卷积和层条件的定义代入，两个空间的形式条件在该拉回下相同。再用有理点子群相等，商测度也由同构推前。因此形式条件等价，且对任意被积函数可按该同构换元。[Lean 源码 · 符号变换、型核和商测度](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=40#L24)

### L45 thetaLarge_move

设 $W$ 的框架由 $W_1$ 的框架经有理换基 $c$ 和酉平移 $k$ 得到。因 $V,V_1$ 具有相同符号，也取对应的有理换基 $c'$ 和酉平移 $k'$。在 $V$ 的商积分用 $k'$ 换元，它共轭有理点子群并保持计数测度和 Haar 测度。对积分核，以有理线性映射 $z\mapsto c'zc^{-1}$ 对应两个点集。该对应在真空向量的秩一直线展开上匹配各项，再由真空向量张成性得到整个核的等式。剩下的系数是 $\operatorname{rankTwist}(\nu^{-1})(\det k/\det k')$，属于单位圆，且与数据和积分变量无关。由此 $\theta_{\mathrm{large}}(W,V;g)$ 等于该系数乘 $\theta_{\mathrm{large}}(W_1,V_1;kg)$。[Lean 源码 · 商积分换元与真空向量检验](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=62#L42)

### L69 SquareLaw

固定有限环 $R$ 与字符 $\chi$。方块关系要求 $L(gx)=\chi(\det g)L(x)$ 和 $L'(yh)=\chi(\det h)L'(y)$。还要求对每对相配的函数 $(\Phi,\Psi)$，有 $\sum_y\Psi(y)L'(y)=c\sum_x\Phi(x)L(x)$。相配表示函数支持在相应的可逆矩阵行、列块上，并在每个可逆补全的两块上按其行列式字符联系。[Lean 源码 · 方块结构](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=72#L67) · [相配数据的定义](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartnerAlgebra.lean#l27-ispartner)

### L76 inclusionDatum

标准包含数据是单点指示函数，矩阵 $\binom{I}{0}$ 处取 $1$，其余取 $0$。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=77#L74)

### L81 nextDatum

对 $n\times a$ 矩阵上的函数 $p$，定义延展函数 $p^+$，令

$$
p^+\left(\begin{pmatrix}X&Y\\0&I_b\end{pmatrix}\right)
=\frac{p(-X)}{|\operatorname{Mat}_{n,b}(R)|},
$$

其余矩阵上取零。右上块 $Y$ 任取，分母使求和等价于对这个块平均。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=82#L79)

### L85 swapFirstTwo

将直和指标 $(a,n,b)$ 重排为 $(n,a,b)$。先用结合律将前两项配在一起，交换它们，再恢复原括号，得到所需双射。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=86#L84)

### L89 sum_eq_sum_fromRows

沿两组行指标将矩阵拆成上下两个块。拼接是拆分的逆映射，所以在全矩阵上的和等于对两个行块的二重和。[Lean 源码 · 按行重新编号求和](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=90#L88)

### L93 sum_eq_sum_fromCols

沿两组列指标拆成左右两个块，再用拼接的逆关系，将全矩阵和改成分别对两个列块求和。[Lean 源码 · 按列重新编号求和](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=95#L92)

### L97 injective_gl_inv_mul_mul

若 $f,g$ 都可逆，映射 $Y\mapsto f^{-1}Yg$ 可以用左乘 $f$、右乘 $g^{-1}$ 复原。因此是单射。[Lean 源码 · 复合两个单射](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=98#L97)

### L106 inclMatrix_inl

标准包含把第一个坐标块原样写入对应的行，在另一块填零，所以矩阵为 $\binom{I}{0}$。[Lean 源码 · 矩阵逐项等式](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=106#L105)

### L111 SquareLaw.sum_eq_nextDatum

记 $I_0$ 为各式尺寸对应的标准包含矩阵。目标是

$$
|\mathrm{GL}_a(R)|\sum_y p(y)L'\left(\binom{y}{I_0}\right)
=c\,|\mathrm{GL}_{n+b}(R)|\sum_x p^+(x)L((I_0,x)).
$$

按 L81 展开右边，将 $x$ 写成 $\begin{pmatrix}-y&S\\0&I_b\end{pmatrix}$，并对 $S$ 平均。固定 $y,S$，令 $w=\binom{-y}{0}$。在交换前两个指标块后，左路线的矩阵 $(I_0,x)$ 变成

$$
\left(w,\begin{pmatrix}I_n&S\\0&I_b\end{pmatrix}\right),
$$

另一条路线的矩阵变成 $\binom{I_a}{-w}$。取由 $w$ 处的单点函数构成的相配数据。其支持分别为 $(gw,g)$ 与 $\binom{h}{-wh}$，其中 $g\in\mathrm{GL}_{n+b}(R)$、$h\in\mathrm{GL}_a(R)$。数据中的逆行列式字符与 $L,L'$ 的等变因子抵消。因此相配关系的两个和分别给出群阶乘相应代表处的值。上式中的剪切矩阵行列式为 $1$ 且固定 $w$，故可作为左路线的代表。最后对 $S$ 平均并乘 $p(y)$ 求和，得到公式。[相配块数据](/proof/notes?file=src%2FNew%2FExchange%2FBlockPartners.lean#l94-partner_block) · [Lean 源码 · 剪切和两个群阶](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=127#L108)

### L130 blockInlGL

在坐标分拆 $b\oplus a$ 上把可逆矩阵 $g$ 嵌为 $\operatorname{diag}(g,I_a)$，再沿给定双射重排坐标。块矩阵乘法表明这是群同态。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=130#L129)

### L134 graphKernel

给定 $k\in\mathrm{GL}_{a+b}(R)$，令 $x_k$ 为 $k^{-1}$ 的末 $a$ 行，$y_k$ 为 $k$ 的前 $b$ 列。在配对 $(x_k,y_k)$ 上置 $\delta_\chi(x_k,y_k)=\chi(\det k)/|\mathrm{GL}_b(R)|$，在其像外延拓为零。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=135#L132)

### L137 graphKernel_invLastRows_firstCols

若两个可逆补全 $k,k'$ 具有同样的 $x,y$，则 $u=k^{-1}k'$ 的首列块是 $\binom{I}{0}$，$u^{-1}$ 的末行块是 $(0,I)$。由后者可知 $u$ 的末行块也是 $(0,I)$。故 $u$ 是单位对角块的上三角矩阵，行列式为 $1$，从而 $\det k=\det k'$。因此 L134 给定的值沿取块映射分解，扩张函数在所有这样的配对上确实取该值。[Lean 源码 · 行列式因子通过取块映射分解](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=139#L137)

### L142 exists_eq_of_graphKernel_ne_zero

核在取块映射的像外按定义为零，所以非零处有可逆补全见证。[Lean 源码 · 证明](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=143#L141)

### L147 graphKernel_equivariant

对变换 $(x,y)\mapsto(f^{-1}xg,g^{-1}yq)$，若原配对来自 $k$，变换后的补全可取 $g^{-1}k\operatorname{diag}(q,f)$，对角块按给定编号排列。其行列式为 $\det(k)\det(q)\det(f)/\det(g)$，所以原核值等于变换后核值乘 $\chi(\det g)/(\chi(\det f)\chi(\det q))$。变换有逆，故也把取块像外的零值配对对应到零值配对。[Lean 源码 · 变换补全并计算行列式](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=153#L145)

### L155 graphKernel_mul_right

在 L147 令 $f=g=1$，再将行列式角色移到另一侧，得到 $\delta_\chi(x,yq)=\chi(\det q)\delta_\chi(x,y)$。[Lean 源码 · 特化](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=156#L155)

### L160 sum_graphKernel_mul

固定 $x=x_k$。若 $\delta_\chi(x,y)\ne0$，某个补全 $k'$ 满足 $x_{k'}=x_k$、$y=y_{k'}$。$y_k,y_{k'}$ 都给出 $\ker x_k$ 的基，因为用 $k^{-1}$ 或 $(k')^{-1}$ 换坐标时，它们都识别成前坐标块。因此 $y=y_kq$，其中 $q\in\mathrm{GL}_b(R)$ 唯一。反过来，这些配对由 $k\operatorname{diag}(q,I)$ 补全。若 $\Psi(yq)=\chi(\det q)^{-1}\Psi(y)$，L155 使每个乘积 $\delta_\chi(x_k,y_kq)\Psi(y_kq)$ 相同。乘上轨道大小 $|\mathrm{GL}_b(R)|$，正好消去定义中的分母，得到 $\chi(\det k)\Psi(y_k)$。[Lean 源码 · 支撑轨道重编号与角色抵消](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=166#L158)

### L171 exists_partner_kernel

设有限交换环满足源码中的 `IsValuationPair` 条件。在每个右 $\mathrm{GL}_b(R)$ 轨道选一个代表。令 $d$ 在代表处为 $|\mathrm{GL}_b(R)|$，其余为零。若 $\delta_\chi(x,y)\ne0$，则 $y$ 有左逆，故该轨道上的右作用自由。于是 $d(yq)$ 的群平均为 $1$，且每个非零 $d(y)\delta_\chi(x,y)$ 等于某个 $\chi(\det k)$，为单位根。

对配对的 $x=x_k,y=y_k$，设 $sy=I$。将 $s$ 与 $x$ 叠成方阵，右乘 $k$ 后得到对角为单位的块三角矩阵，故叠成的方阵可逆。如果 $y$ 的第一个行块有左逆，$s$ 可只使用第一块坐标。查看叠成方阵的逆在另一坐标块上的乘积等式，即得 $x$ 的第二列块有左逆。第二行块的情形交换两块即可。[Lean 源码 · 轨道平均与互补块左逆](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=188#L168)

若 $y$ 有一个行块有左逆，整个 $y$ 有左逆。赋值对的补全引理给 $y=y_j$。取测试函数 $\Psi(u)=\delta_{\chi^{-1}}(x_j,u)$，并置 $\Phi(x)=\sum_u\delta_\chi(x,u)\Psi(u)$。L160 给出 $\Phi(x_k)=\chi(\det k)\Psi(y_k)$，非零支撑由核的定义给出，所以它们相配。将其代入方块关系。用 L155 与 $L'$ 的右等变性，两个和均沿 $y_jq$ 轨道消去相反的行列式角色，留下公共因子 $\chi(\det j)^{-1}$。消去该非零因子，得到

$$
L'(y)=c\sum_x\delta_\chi(x,y)L(x).
$$

[Lean 源码 · 选取核测试函数并应用相配关系](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=193#L189)

[Lean 源码](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=193#L171)

### L202 SquareLaw.sum_fourier_eq_nextDatum

设 $n=|N|$、$t=|T|$，加法角色 $\psi$ 和乘法角色 $\chi$ 都本原。记 $\widehat f(\rho)=\sum_v f(v)\psi(\operatorname{tr}(\rho v))$。欲证

$$
\sum_y\widehat{\overline p}(y)L'\left(\binom y{I_0}\right)
=\gamma c\sum_x\widehat{\overline{p^+}}(x)L((I_0,x)),
\qquad
|\gamma|^2=|R|^{-t(t+2n)}.
$$

在 L111 中取 $p$ 为 $\widehat{\overline p}$。因两群阶同为 $|\mathrm{GL}_{n+t}(R)|$，可立即消去。右边只在 $x_{21}=0,x_{22}=I_t$ 上取值，因子是 $\widehat{\overline p}(-x_{11})/|R|^{nt}$。

另一方面，直接展开 $\widehat{\overline{p^+}}(x)$。被变换的数据矩阵的右上块自由。对该块应用本原加法角色的正交性，迫使 $x_{21}=0$，其计数消去 $p^+$ 的分母。于是展开式为 $\mathbf1_{x_{21}=0}\widehat{\overline p}(-x_{11})\psi(\operatorname{tr}(x_{22}))$。

固定 $x_{11},x_{12}$，将 $L((I_0,x))$ 视为右下 $t\times t$ 块 $D$ 的函数 $S(D)$。由方块的左等变性，$S(gD)=\chi(\det g)S(D)$。令 $\mathcal G=\sum_D\chi(\det D)\psi(\operatorname{tr}D)$。矩阵高斯和公式给

$$
\overline{\mathcal G}\sum_D\psi(\operatorname{tr}D)S(D)
=|R|^{t^2}S(I_t),\qquad
|\mathcal G|^2=|R|^{t^2},
$$

后式是取 $S(D)=\chi(\det D)$ 的情形。因此取 $\gamma=\overline{\mathcal G}/|R|^{(n+t)t}$，就把 Fourier 变换后的求和化回上面只取 $x_{22}=I_t$ 的求和，并得到要求的模平方。[矩阵高斯和的证明](/proof/notes?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean#l73-matrix_gauss_sum) · [Lean 源码 · Fourier 展开、正交性与高斯和](/?file=src%2FNew%2FExchange%2FSquareLawFourier.lean&view=source&end=220#L199)
