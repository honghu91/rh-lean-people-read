# Weyl 矩阵系数与紧酉群上的 Schur 正交

令 $\rho$ 表示权 $(\kappa,e)$ 的共轭 Weyl 表示，$\langle\ ,\ \rangle$ 为其 Gram 型，第一变量共轭线性。定号情形的无穷位群是紧酉群的乘积。对秩一矩阵做共轭平均，可将其矩阵系数的积分直接用迹计算。

### L22 algFormCoeff

代数形式 $\phi$ 在有限阿代尔酉群上取向量值。固定线性泛函 $\ell$，定义

$$
F_{\phi,\ell}(x,g_f)=\ell\bigl(\rho(x^{-1})\phi(g_f)\bigr).
$$

先在有限分量取值，再对所得向量施加无穷位作用，最后应用 $\ell$。三步均对 $\phi$ 线性。 [Lean 源码 · 合成有限评价、无穷位表示与泛函](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean&view=source&end=24#L20)

### L28 ofAlgForm

在 L22 取泛函 $u\mapsto\langle v^+,u\rangle$，其中 $v^+$ 是参数 $l$ 所确定的最高向量。得到从代数形式到标量函数的线性映射。 [Lean 源码 · 以最高向量的 Gram 配对作为泛函](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean&view=source&end=29#L26)

### L31 Space.IsStd.eq_stdSpace

标准空间的标架为 $I$，符号均为 $1$。在这个符号类型上，$V$ 与标准正定空间有同一标架，因此由有标架空间的外延性，$V$ 等于标准正定空间。 [Lean 源码 · 用恒等标架确定整个空间](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean&view=source#L31) · [标架确定厄米空间](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceBasic.lean#l48-spaceext)

### L33 Space.IsStd.std_induction

给定标准空间的类型实例，先用符号等式将符号变成恒 $1$，再由 L31 将其空间换成标准正定空间。因此要证明对任意标准空间成立的性质，只须验证这一标准对象。 [Lean 源码 · 消去标准符号及标准标架的等式](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean&view=source&end=34#L33)

### L39 Weyl 指标非空

在各位点选坐标编号形成置换阵。对应的 Weyl 评价向量由置换阵的 Gram 范数公式具有平方范数 $1$。若其指标集为空，任何坐标向量都是零，平方范数为 $0$，矛盾。 [Lean 源码 · 用置换阵评价向量的非零范数推出非空](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean&view=source&end=40#L39) · [置换阵评价的范数公式](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranchingVector.lean#l62-polyrepweylnormsq_weyleval_permarray)

### L43 star_highestVector

最高向量是 Weyl 多项式在由 $l$ 确定的 $0,1$ 阵列上的评价。评价与复共轭相容，而该阵列被复共轭固定，所以最高向量被复共轭固定。 [Lean 源码 · 将共轭移入评价并固定阵列的条目](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean&view=source&end=44#L42)

### L49 conj_gramForm

Gram 矩阵 $G$ 正定，尤其 $G^*=G$。因此对 $\xi^*G\eta$ 取共轭，得到 $\eta^*G\xi$，即 $\overline{\langle\xi,\eta\rangle}=\langle\eta,\xi\rangle$。 [Lean 源码 · 使用正定 Gram 矩阵的厄米性](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean&view=source&end=50#L49)

### L52 exists_equiv_decrPosition

设 $l$ 在有限指标集上单射。按 $l$ 的值递减排列，得到编号双射 $p$，其中 $p(a)$ 等于 $l$ 值严格超过 $l(a)$ 的指标数。改用 $-l$ 时大小次序反转，故相应位置是 $|n|-1-p(a)$。 [Lean 源码 · 用注入的整数权排序并计算反序编号](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean&view=source&end=55#L52)

### L57 continuous_conjWeylRep

固定向量 $\xi$。共轭 Weyl 矩阵由逐项复共轭、Schur 多项式和可逆行列式的整数幂构成。这些操作在群上连续，再与固定列向量相乘，故 $x\mapsto\rho(x)\xi$ 连续。 [Lean 源码 · 展开 Weyl 表示后组合连续运算](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean&view=source&end=58#L57)

### L63 exists_intertwining_mean

设 $S,R$ 是紧群的两个矩阵表示，$M$ 是连接它们的矩形矩阵，且 $g\mapsto S(g)MR(g^{-1})$ 连续。取逐条目 Haar 积分

$$
B=\int S(g)MR(g^{-1})\,dg.
$$

对 $g$ 左乘 $y$，被积矩阵变成 $S(y)S(g)MR(g^{-1})R(y^{-1})$。Haar 左不变性给 $B=S(y)BR(y^{-1})$，即 $BR(y)=S(y)B$。任意复线性泛函在有限维矩阵空间上都连续，可移过积分，因此其对被积矩阵的平均就是在 $B$ 上的取值。 [Lean 源码 · 将左平移与每个线性泛函的积分相比较](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean&view=source&end=71#L60)

### L78 weylRep_coeff_eq_prod_weightMinors

设 $g$ 为各位点的一般线性群元。在位点 $\tau$，取坐标编号 $p_\tau$，令 $I_{\tau,h}$ 为最先的 $h$ 个编号，取相应置换阵的 Weyl 评价向量 $v$。由 Gram 矩阵与 Weyl 核的相容性，$v^{\mathsf T}G\rho_{\mathrm{Weyl}}(g)v$ 可由行代换后的最高权多项式的评价算出。两端取同一置换阵时，高度为 $h$ 的子式变为 $\det(g_\tau|_{I_{\tau,h}})$。计入行列式扭转，该位点的因子为

$$
(\det g_\tau)^{e_\tau}\prod_{0\le h<n_\tau}
\det(g_\tau|_{I_{\tau,h}})^{\kappa_\tau(h)}.
$$

在位点 $\tau$，将权写成 $L_{\tau,i}=e_\tau+\sum_{p_\tau(i)<h<n_\tau}\kappa_\tau(h)$。对 $0<h<n_\tau$，使阈值集合 $\{i:L_{\tau,i}\ge t\}$ 恰为 $I_{\tau,h}$ 的整数 $t$ 有 $\kappa_\tau(h)$ 个，因为相邻两权值之差就是该列数。整块出现于 $t\le e_\tau$，而定义在 $t\le0$ 除以整行列式。两重区间的公共部分逐项约去，剩下的整行列式指数为 $e_\tau$，其中负指数由分母贡献。空块的子式为 $1$，秩零时因子同为 $1$。故上述因子就是该位点的权子式，再对位点相乘。 [Lean 源码 · 展开 Weyl 核并按列高重组权子式](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean&view=source&end=89#L75) · [按整数阈值定义的权子式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean#l33-weightminors)

### L94 schur_orthogonality

取归一化 Haar 测度，令 $M:b\mapsto\langle a,b\rangle c$。用 L63 平均 $\rho(x)M\rho(x^{-1})$，所得矩阵 $B$ 与所有 $\rho(x)$ 交换。复共轭在紧酉群上满射，且 Weyl 行列式扭转是可消去的非零标量，故 $B$ 与所有酉矩阵的 Schur 作用交换。由 Schur 引理，$B=\lambda I$。

共轭保持迹，所以 $\operatorname{tr}(B)=\operatorname{tr}(M)=\langle a,c\rangle$。记维数为 $D$，可得 $\lambda=\langle a,c\rangle/D$。将 $B$ 作用于 $b$ 再应用线性泛函 $f$，就得到

$$
\int f(\rho(x)c)\,\langle a,\rho(x^{-1})b\rangle\,dx
=D^{-1}\langle a,c\rangle f(b).
$$

[Lean 源码 · 用交织平均和迹来计算标量](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean&view=source&end=102#L91) · [与紧酉 Schur 作用交换则为标量](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean#l40-scalar_of_commute_schur)

### L106 gramForm_highestVector_self

各位点的 $l$ 单射时，L52 给出相应的坐标编号双射。最高向量由这些编号的置换阵评价得到。用该评价向量的平方 Gram 范数公式，得到 $\langle v^+,v^+\rangle=1$。 [Lean 源码 · 用递减排序得到置换阵后套用范数公式](/?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean&view=source&end=108#L104)
