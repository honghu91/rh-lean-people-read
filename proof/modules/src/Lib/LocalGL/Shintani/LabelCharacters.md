# 半直积上的字符下降与 Green 字符定理

有限域扩张 $k'/k$ 的 Galois 群作用在 $\mathrm{GL}_m(k')$ 上。证明先在各个 Galois 分量构造扭曲范数的代表元，利用纤维平均证明下降与诱导相容，再用环面范数得到 Brauer 虚字符的提升。最后结合 Hall 代数中的正交性，得到平方自由标签的不可约字符。[继续阅读 Shintani 提升](/proof/notes?file=src%2FLib%2FLocalGL%2FShintani%2FShintaniLifting.lean#l174-shintani_lift_labelchar)

### L23 DescendsOnCoset

设 $\pi:E\to\Gamma$，$j:G\to E$，固定 $\sigma\in\Gamma$，记 $a=\operatorname{ord}(\sigma)$。如果对每个满足 $\pi(s)=\sigma$ 且 $s^a=j(\gamma)$ 的配对 $(s,\gamma)$ 都有 $h(s)=f(\gamma)$，就称 $h$ 在该分量下降为 $f$。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=24#L22)

### L27 conjCount

$C_\pi(s,t)$ 计数满足 $xtx^{-1}=s$ 的 $x\in\ker\pi$。它用复数值的指示函数表示，便于进入字符内积。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=27#L26)

### L31 induceClassFn

对于 $\rho:E'\to E$，诱导函数定义为

$$
\left[\operatorname{Ind}_{\rho}h\right](s)
=[E':\ker(\pi\circ\rho)]\,
\underset{t\in E'}{\operatorname{mean}}\,
C_\pi(s,\rho(t))h(t).
$$

计数函数实值，所以将它放在共轭线性的内积第一项，得到同一个公式。计数非零时必有 $(\pi\circ\rho)(t)=\pi(s)$。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=32#L29)

### L36 IsRootChoice

一组根代表元由单射 $j:G\to E$ 和映射 $r:G\to E$ 给出。要求 $r(\gamma)$ 位于 $\sigma$ 分量，且 $r(\gamma)^a=j(\gamma)$。还要求 $r(v\gamma v^{-1})=j(v)r(\gamma)j(v)^{-1}$。如果 $x\in\ker\pi$ 将某个 $r(\delta)$ 共轭到 $r(\gamma)$，必须有 $x\in j(G)$。最后一项将纤维的共轭问题化为 $G$ 内的共轭问题。[Lean 源码 · 结构](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=40#L34)

### L47 conjCount_conj

若 $\pi(u)=\pi(y)$，映射 $x\mapsto yxu^{-1}$ 给出核中共轭子的一一对应。原等式 $xtx^{-1}=s$ 对应于以 $utu^{-1}$ 和 $ysy^{-1}$ 替换两端后的等式，且 $\pi(yxu^{-1})=1$。逆映射为 $x'\mapsto y^{-1}x'u$，所以两种计数相等。[Lean 源码 · 换元](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=49#L46)

### L51 induceClassFn_mem_virtualChars

假设 $\pi\circ\rho$ 满射，$h$ 是系数来自给定半环的字符线性组合。对 $y\in E$，取 $u\in E'$ 使 $\pi(\rho(u))=\pi(y)$。在诱导平均中用 $u$ 共轭换元，由 L47 和 $h$ 的类函数性可知诱导函数同样是类函数。

用任一 $E$ 的字符 $\chi$ 与诱导函数取内积。交换求和，对固定 $t$ 和 $x\in\ker\pi$，恰有一项 $s=x\rho(t)x^{-1}$。此处 $\chi(s)=\chi(\rho(t))$。计数产生的因子 $|\ker\pi|/|E|$ 与 $[E':\ker(\pi\circ\rho)]$ 抵消，因为两边投影满射到同一群。因此所得内积等于 $\langle\chi\circ\rho,h\rangle$。限制仍是字符，故该内积属于给定系数半环，字符判据给出结论。[字符判据](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FIrreducibleCharacters.lean#l20-irreducible_criteria_of_isclassfunction) · [Lean 源码 · 类函数与互反](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=58#L51)

### L66 exists_isRootChoice

设 $\sigma$ 半线性地作用在 $k'$-代数 $S$ 上，$j$ 将有限群 $G$ 同构到 $\sigma$ 固定的单位群。令 $A=k'[\mathbb Z/|G|\mathbb Z]$，记循环生成元为 $e$，系数作用记为 $\widetilde\sigma$。基域自同构的驯性沿标量嵌入传到 $A$ 的系数作用，周期取 $a=\operatorname{ord}(\sigma)$。用同余层级 $1$ 的范数满射，固定单位 $e$ 有范数原像 $z\in A^\times$。对 $\gamma\in G$，由 $e\mapsto j(\gamma)$ 诱导 $k'$-代数映射 $L_\gamma:A\to S$，因为 $\gamma^{|G|}=1$。其像的单项式部分固定，所以 $L_\gamma$ 与两边的半线性作用相容。令

$$
r(\gamma)=(L_\gamma(z),\sigma).
$$

半直积乘法给出 $r(\gamma)^a=(L_\gamma(\prod_{i=0}^{a-1}\widetilde\sigma^i z),1)=(j(\gamma),1)$。由于 $L_\gamma(z)$ 是 $j(\gamma)$ 的多项式，它落在任何包含 $j(\gamma)$ 的 $k'$-子代数中，且在对 $j(\gamma)$ 共轭时作同样的共轭变换。

若 $(u,1)$ 共轭 $r(\delta)$ 到 $r(\gamma)$，取 $a$ 次幂得 $u j(\delta)u^{-1}=j(\gamma)$。多项式关系给出 $L_\gamma(z)=uL_\delta(z)u^{-1}$。另一方面，半直积共轭公式给出 $L_\gamma(z)=uL_\delta(z)\sigma(u)^{-1}$。消去单位后得到 $u=\sigma(u)$，故 $u\in j(G)$。[范数满射](/proof/notes?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean#l170-istameatlevelexists_norm) · [Lean 源码 · 构造并核对根代表元](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=85#L64)

[Lean 源码](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=87#L66)

### L89 半直积的有限性

半直积的底层集合与 $G\times\Gamma$ 双射，两因子有限，所以半直积有限。[Lean 源码 · 实例](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=89#L89)

### L91 finMean_ite

将半直积上的 $w$ 在恒等分量改为 $u$。平均值的改变量只来自 $|G|$ 个点，并等于 $\big(\operatorname{mean}_G u(g,1)-\operatorname{mean}_G w(g,1)\big)/|\Gamma|$。将它加到 $w$ 在全群的平均，得到所求公式。[Lean 源码 · 分离恒等分量](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=93#L91)

### L98 IsIrrChar.extend_semidirect

设 $Y$ 是 $G$ 上受 $\Gamma$ 保持的不可约字符，$\Phi$ 是半直积上的整系数虚字符，令 $N=|\Gamma|$、$Z=\Phi|_G$。假设 $N\langle\Phi,\Phi\rangle=\langle Z,Z\rangle+N-1$，且 $\langle Y,Z\rangle=1+Nm$，其中 $m\in\mathbb Z$。令 $\Psi$ 在恒等分量等于 $Y$，在其余分量等于 $\Phi$。这是类函数。由 L91 得 $\|\Psi\|^2=1$，且 $\Psi(1)=Y(1)>0$。

在不可约性判据中取 $I$ 为 $Y$ 在恒等分量的零延拓，则 $\langle I,\Psi\rangle=1/N$。设测试字符 $\chi$ 满足判据的非零和移位条件，写 $X=\chi|_G$。对 $y\in G$，变换求和变量并用 $Y$ 的字符内积恒等式，得到

$$
\langle \chi,I(\,\cdot\, y)\rangle
=\frac1N\overline{\langle Y,X(\,\cdot\, y^{-1})\rangle}
=\langle\chi,I\rangle\,\frac{Y(y)}{Y(1)}.
$$

判据的移位条件于是给出 $X=(\chi(1)/Y(1))Y=nY$，其中 $n=\langle Y,X\rangle$ 为整数重数。再次分离恒等分量，得到

$$
\langle\chi,\Psi\rangle
=\langle\chi,\Phi\rangle+\frac{n-n(1+Nm)}{N}
=\langle\chi,\Phi\rangle-nm\in\mathbb Z.
$$

因此 $\Psi$ 通过不可约性判据。[不可约性判据及其证明](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FIrreducibleCharacters.lean#l20-irreducible_criteria_of_isclassfunction) · [Lean 源码 · 替换恒等分量与内积检验](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=113#L95)

### L118 IsRootChoice.apply_emb_eq_one

从 $j(\gamma)=r(\gamma)^a$ 取投影，得到 $\pi(j(\gamma))=\sigma^a=1$。所以 $j(G)$ 在核中。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=118#L117)

### L120 IsRootChoice.classInner_eq_fibre_mean

记 $K=\ker\pi$。对 $K/j(G)$ 选左陪集代表 $x$，将 $([x],\gamma)$ 映到 $x r(\gamma)x^{-1}\in\pi^{-1}(\sigma)$。若两点同像，两代表元的比共轭两个根代表元。由根代表元条件，比属于 $j(G)$。于是同一陪集的选定代表元相等，再从 $a$ 次幂及 $j$ 的单射性得到 $\gamma$ 相等。这是单射。定义域有 $[K:j(G)]|G|=|K|$ 个元素，纤维也有 $|K|$ 个元素，所以是双射。

由此，每个 $s$ 都由根代表元经核内共轭得到。若 $h,g$ 在核共轭下不变，并分别下降为 $f,f'$，则在 $( [x],\gamma )$ 处的乘积值为 $\overline{f(\gamma)}f'(\gamma)$。全纤维平均等于 $G$ 上的内积。将纤维外补零后对 $E$ 求平均，需要再乘 $[E:K]$，即源码中的归一化因子。[Lean 源码 · 陪集双射与平均](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=135#L120)

### L138 IsRootChoice.restrict_subgroup

若 $H\le E$，令 $H_0=j^{-1}(H)$，并假设 $r(H_0)\subset H$。原来的幂关系和共轭等变关系直接限制到 $H_0$。核内共轭子若位于 $H$，它在原群中属于 $j(G)$，所以属于 $j(H_0)$。这证明限制后的根代表元仍满足全部条件。[Lean 源码 · 限制](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=140#L137)

### L142 IsRootChoice.descendsOnCoset_comp

设 $g$ 在核共轭下不变，且 $s^a=j(\gamma)$。由于 $s$ 与其幂交换，它属于 $H=Z_E(j(\gamma))$。同样，每个 $\delta$ 若与 $\gamma$ 交换，则 $r(\delta)$ 由共轭等变性与 $j(\gamma)$ 交换。因此可在 $H$ 内用 L138 和 L120 写成 $s=xr(\delta)x^{-1}$，其中 $x\in H\cap\ker\pi$。取 $a$ 次幂得 $j(\gamma)=xj(\delta)x^{-1}$。由于 $x$ 固定 $j(\gamma)$，故 $j(\delta)=j(\gamma)$，继而 $\delta=\gamma$。所以 $g(s)=g(r(\gamma))$，这给出下降。[Lean 源码 · 在中心化子内使用纤维双射](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=147#L142)

### L149 DescendsOnCoset.induce

设 $\rho:E'\to E$ 与 $j':G'\to E'$、$j:G\to E$ 在映射 $\rho_0:G'\to G$ 下相容，两边都已有根代表元。设 $h$ 下降为 $f$，而类函数 $F$ 满足 $\langle F,\chi\rangle=\langle f,\chi\circ\rho_0\rangle$ 对所有类函数 $\chi$ 成立。要证 $\operatorname{Ind}_\rho h$ 下降为 $F$。

取 $\pi(s)=\sigma$、$s^a=j(\gamma)$。诱导计数只保留 $E'$ 中投影为 $\sigma$ 的部分。L47 给出计数函数的核共轭不变性，L142 使它在 $E'$ 的该纤维下降为 $\delta\mapsto C_\pi(s,r(\rho_0(\delta)))$。用 L120 将诱导平均化到 $G'$。再按 L142 把 $s$ 换为 $r(\gamma)$。根代表元的共轭子条件使这个计数恰为

$$
\#\{v\in G:v\rho_0(\delta)v^{-1}=\gamma\}.
$$

在互反假设中取 $\chi$ 为 $\eta\mapsto\#\{v\in G:v\eta v^{-1}=\gamma\}$，并取复共轭。由该计数在 $G$ 上的平均与 $F$ 的类函数性，得到诱导值为 $F(\gamma)$。[Lean 源码 · 用纤维平均传递诱导](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=166#L149)

### L171 simClassOf_submatrix

用同一个索引双射同时重排矩阵的行和列，对应于用坐标重排线性同构共轭线性算子。因此两矩阵的相似类相同。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=172#L171)

### L174 exists_eq_evalGL

若两个可逆矩阵的线性算子有同一相似类，给出相似的线性同构在一般线性群里就是共轭元。类函数 $Y$ 在这两个矩阵上相等，故沿“取相似类”映射分解。在其像以外可任意延拓，得到 Hall 函数 $X$，其 $\mathrm{GL}_n$ 上的取值为 $Y$。[Lean 源码 · 沿相似类分解](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=178#L174)

### L182 classInner_evalGL_prod

设各块 $a$ 的大小为 $n_a$，$P$ 为稳定相应旗标的抛物子群。令 $F_a$ 为 Hall 函数，$Y$ 为一般线性群上的类函数。对每个 $F_a$ 先取秩 $n_a$ 的部分。则这些分量的 Hall 乘积与 $Y$ 的内积等于

$$
\underset{p\in P}{\operatorname{mean}}
\left(\prod_a\overline{F_a(p_a)}\right)Y(p),
$$

其中 $p_a$ 是对角块。证明按块集合归纳。空块时空间秩为零。取最大块，将坐标分成该块和其余块。Hall 乘积的秩内积经倾斜算子改写成两个对角算子加一个任意非对角块的平均。归纳假设把其余部分变成其抛物子群的平均。整个 $P$ 中的矩阵与“其余块的抛物子矩阵、最大块的可逆矩阵、两部分之间的任意块”的三元组双射。代入并用 L171 消除坐标重排，得到右边的平均。[Lean 源码 · 归纳与分块参数化](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=204#L179)

### L212 galActionGL

将域自同构逐项作用在矩阵上，保持矩阵乘法和单位矩阵，逆操作来自逆自同构，因此定义了 Galois 群到 $\mathrm{GL}_n(k')$ 的群自同构群的同态。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=213#L212)

### L216 GalSemidirect

用逐项作用形成半直积 $\mathrm{GL}_n(k')\rtimes\operatorname{Gal}(k'/k)$。恒等 Galois 分量识别为 $\mathrm{GL}_n(k')$。[Lean 源码 · 缩写](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=216#L215)

### L223 HasFixedField

$k_0$ 是 $\sigma$ 的不动域，表示 $k_0\to k'$ 的像恰是被 $\sigma$ 固定的元素集合。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=223#L220)

### L227 DescendsTo

半直积上的 $\Phi$ 下降为定义在 $k_0$ 上的 Hall 函数 $X$，表示对每个不动域恰为 $k_0$ 的 $\sigma$，只要 $s$ 在 $\sigma$ 分量且 $s^{\operatorname{ord}(\sigma)}$ 等于嵌入的 $\gamma\in\mathrm{GL}_n(k_0)$，就有 $\Phi(s)=X(\gamma)$。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=228#L225)

### L234 HasCommonLift

在固定的坐标系中，如果存在一个系数来自 $Z$ 的半直积虚字符，同时下降为底域上的 $F$ 与扩域上的 $F'$，就称它们有共同提升。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=234#L232)

### L238 Lift

提升关系要求对每个自然数秩 $m$，在 $m$ 维坐标系上有共同提升。各秩可分别选取见证。[Lean 源码 · 定义](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=238#L236)

### L245 Lift.exists_descendsTo

对任意有限坐标集，用双射重编号到标准的 $m$ 元坐标集。此线性群同构与 Galois 作用交换，所以可从半直积拉回该秩的虚字符。它保群幂和投影，L171 保证 Hall 取值也不变，因此原来的两个下降等式仍成立。[Lean 源码 · 拉回与重编号](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=249#L242)

### L251 evalGL_conj

共轭一般线性群元素相当于更换线性算子的基，保其相似类。任何 Hall 函数在该群上的取值因此是类函数。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=252#L251)

### L254 exists_isRootChoice_GL

对矩阵代数应用 L66。被 $\sigma$ 固定的可逆矩阵，矩阵元都在不动域 $k_0$ 的像中，下降到 $k_0$ 后行列式仍非零。反向包含由固定域定义得到。因此固定单位群正是 $\mathrm{GL}_n(k_0)$ 的像。逐项作用满足半线性条件，L66 同时给出根代表元在指定子代数中的保留性质。[Lean 源码 · 核对固定单位与半线性](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=260#L254)

### L264 DescendsTo.iff_comp_inl_eq_evalGL

若一个自同构的不动域为整个 $k'$，它固定每个元素，所以等于恒等。恒等元的阶为 $1$，下降条件就是 $\Phi(g,1)=F'(g)$，两个方向由此等价。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=265#L264)

### L267 Lift.exists_lift_of_descendsTo

若每个秩有一个下降为 $F$ 的半直积虚字符 $\Phi_m$，其恒等分量上的限制仍是虚字符，因而是类函数。用 L174 将每个限制延拓为 Hall 函数。定义 $G(c)$ 为维数 $\dim c$ 对应的那个延拓在 $c$ 上的值。L264 保证每个 $\Phi_m$ 都下降为 $G$ 的秩 $m$ 取值，从而得到全秩的提升。[Lean 源码 · 按秩拼合](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=272#L267)

### L277 exists_descendsTo_of_gal_trivial

假设 Galois 群平凡，扩域类函数 $F'$ 是一个虚字符，且在嵌入的底域群上等于 $F$。沿半直积的第一投影拉回 $F'$ 得虚字符 $\Phi$。唯一 Galois 分量是恒等分量，幂的指数为一，两边的下降条件分别化为 $F'$ 的定义和给定的一致性。[Lean 源码 · 构造](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=281#L274)

### L284 Lift.rankPart_of_descendsTo

若 $F,F'$ 在秩 $m$ 有共同提升，则用原有虚字符见证该秩的下降。两边取秩 $m$ 分量后在其他秩都为零，取零虚字符见证这些秩。[Lean 源码 · 按秩取见证](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=285#L283)

### L287 Lift.lift_constOne

每个秩的半直积上取平凡字符，它在每个分量都为 $1$，所以同时下降为底域和扩域上的常数函数。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=287#L287)

### L289 Lift.one

Hall 乘法的单位是常数函数的秩零分量。由 L287 的常数提升和 L284 的秩限制得到其提升。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=289#L289)

### L291 Lift.evalGL_mem_virtualChars

本引理的两个 Hall 函数 $F,G$ 都定义在 $k$ 上，所用提升是平凡扩张 $k/k$ 的提升。由 L245 在给定坐标集取到虚字符见证。将它限制到恒等分量，由 L264 等于 $F$ 在 $\mathrm{GL}_n(k)$ 上的取值。限制沿群同态保虚字符，故得结论。[Lean 源码 · 取虚字符限制](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=293#L291)

### L295 Lift.sub

系数环允许加法逆元，所以两个提升在每秩可取半直积虚字符之差。下降逐点定义，故其差分别下降为 $F-G$ 和 $F'-G'$。[Lean 源码 · 相减](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=296#L295)

### L302 Lift.mul

设 $F$ 提升到 $F'$，$G$ 提升到 $G'$。在秩 $m$，对每个分拆 $m=a+(m-a)$，取相应二块抛物子群与 Galois 群组成的半直积。将两块上的提升字符沿对角块映射拉回，再逐点相乘。虚字符的乘法来自张量积，因此仍是虚字符。把它诱导到全群半直积并对 $a$ 求和，得到该秩的候选提升。

对底域和扩域两边分别检查下降。由 L254，根代表元保留在包含原块矩阵的分块三角子代数中。用 L138 将根代表元限制到相应抛物子群，块映射保幂，故块上的下降给出乘积函数的下降。L149 将下降传到诱导后，L182 识别下降后的函数为该分块对应的 Hall 乘积。求和枚举所有可能的稳定子空间维数，故恰给出 $F*G$ 和 $F'*G'$。[Lean 源码 · 构造分块的诱导和并核对下降](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=318#L299)

[Lean 源码](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=319#L302)

### L321 Lift.mulMu

记 $\mathbf1$ 为各秩的常数函数，$1$ 为 Hall 单位，$\mu$ 是 $\mathbf1$ 的 Hall 逆。因 $1-\mathbf1$ 的秩零分量为零，其 $m+1$ 次 Hall 幂在秩不超过 $m$ 时消失。由有限几何和恒等式，

$$
\sum_{i=0}^m(1-\mathbf1)^i
=\mu-(1-\mathbf1)^{m+1}*\mu,
$$

这个有限和在秩 $m$ 等于 $\mu$。每一项由已有的提升作 Hall 乘法、加减得到，故两域上的秩 $m$ Möbius 函数有共同的虚字符见证。将此见证与原来 $F,F'$ 的见证逐点相乘，得到 $F\mu,F'\mu$ 的下降。[Lean 源码 · 截断与逐点乘法](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=326#L321)

### L328 Lift.rankPart_mulMu_mul_constOne

先用 L321 逐点乘 $\mu$，再用 L302 作与常数函数的 Hall 乘积，最后按 L284 取秩 $m$ 的部分。若 $m$ 偶，符号为 $1$。若 $m$ 奇，取该提升的加法逆元，得到两边同时乘 $(-1)^m$ 的提升。[Lean 源码 · 按奇偶取符号](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=333#L328)

[Lean 源码](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=335#L328)

### L336 exists_norm_char_semidirect

设 Galois 群经 $\alpha$ 作用在 $S^\times$ 上，$\nu:S\to\mathbb C$ 为乘法同态。令

$$
\vartheta(t,\sigma)
=\prod_{\tau\in\operatorname{Gal}(k'/k)}\nu(\alpha(\tau)t).
$$

半直积乘法中的 $\alpha(\sigma)$ 只将因子按 $\tau\mapsto\tau\sigma$ 置换，所以 $\vartheta$ 乘法性成立，并给出一维字符。如果 $\sigma$ 的不动域为 $k$，它生成 Galois 群，上式等于 $\nu$ 在 $s^{\operatorname{ord}(\sigma)}$ 的单位分量上的值。因此当该幂等于嵌入的 $u$ 时，$\vartheta(s)=\nu(u)$，正是下降关系。[Lean 源码 · 范数角色和周期乘积](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=344#L335)

### L352 simClassOf_leftMulMatrix

若 $b$ 是有限代数 $A$ 的基，则坐标同构把左乘 $x\mapsto tx$ 变为其矩阵 $\operatorname{Mat}_b(t\cdot)$。相似类在该同构下保持。[Lean 源码 · 证明](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=354#L351)

### L363 exists_torus_induced_descendsTo

设 $[L:k]=m$，令 $D=k'\otimes_k L$，给定 $k'$-代数映射 $\phi:D\to K$ 与乘法角色 $\theta$。由 $L/k$ 的基延拓到 $D/k'$ 的基。用左乘矩阵把 $D^\times$ 嵌入 $\mathrm{GL}_m(k')$。在延拓基上，Galois 作用等于对系数逐项作用，所以该嵌入与 Galois 作用相容。由 L336，$\theta\circ\phi$ 给出 $D^\times\rtimes\operatorname{Gal}(k'/k)$ 的范数角色。沿嵌入诱导，得到半直积上的字符 $\Phi$。这里用自然数系数的字符组合及其对直和的封闭性得到真正字符。

对固定域为 $k$ 的 $\sigma$，用延拓基展开，固定向量恰是 $1\otimes L$，固定单位恰是嵌入的 $L^\times$。范数角色下降为 $u\mapsto\theta(\phi(1\otimes u))$。按 L149，$\Phi$ 的下降由底域上的环面诱导互反给出。尖型函数的环面平均公式将其内积识别为 $C_\theta\mu$ 的秩 $m$ 内积，所以 $\Phi$ 下降为 $C_\theta\mu$。[环面内积公式](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean#l81-rankinner_greencuspidal_mulmu) · [Lean 源码 · 构造与底域固定单位](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=388#L359)

扩域侧使用恒等分量。其上的限制为从 $D^\times$ 诱导的范数角色。若候选 $X$ 满足对每个 Hall 函数 $B$ 都有

$$
\langle X,B\rangle_m
=\underset{t\in D^\times}{\operatorname{mean}}
\overline{\theta\left(\phi\left(\prod_\tau\tau t\right)\right)}\,B(m_t),
$$

其中 $m_t$ 是左乘算子的相似类，则由 L174 可用任意一般线性群类函数作检验。L149 的诱导互反给出 $\Phi$ 也下降到 $X$。[Lean 源码 · 扩域互反](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=388#L379)

### L392 exists_lift_brauerLift

记 $C=C_\theta$ 为尖型函数，$B=B_\theta$ 为 Brauer 根和，$\mathbf1$ 为 Hall 常数函数，$\mu$ 为 Möbius 函数。已有恒等式 $C=(B\mu)*\mathbf1$ 和 $C*\mathbf1=-B$，其中紧邻的 $\mu$ 表示逐点乘。L363 在每个正秩选取相应次数的有限域 $L$，再用 $K$ 的代数闭性取得所需映射 $\phi$，于是给出 $C\mu$ 的见证。秩零时 $C=0$。L267 将这些见证合成全秩提升。[尖型函数与常数的 Hall 乘积](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean#l98-hallgreencuspidal_mul_constone)

接下来归纳构造可提升的 $J$，使 $J=-C$ 在低秩成立。低于秩零的条件为空，可从 $J=\mathbf1$ 开始。假设 $E=C+J$ 在秩 $<m$ 时为零。定义

$$
J_{\mathrm{new}}
=\left(C\mu-\big(J*\mathbf1-J\big)\mu\right)*\mathbf1 .
$$

由 L295、L302、L321，该表达式仍有提升。将 $J=-C+E$ 代入并用上面两条恒等式，得到

$$
J_{\mathrm{new}}=-C-\big((E*(\mathbf1-1))\mu\big)*\mathbf1.
$$

因为 $\mathbf1-1$ 的秩零分量为零，误差 $E*(\mathbf1-1)$ 在秩 $\le m$ 都为零。逐点乘 $\mu$ 保持消失，随后作 Hall 乘积也不会降低可能的最小秩。因此 $J_{\mathrm{new}}=-C$ 在秩 $\le m$ 成立。对每个秩取已达到该秩的见证，用 L267 合成 $-C$ 的提升，再作与 $\mathbf1$ 的 Hall 乘积，得到 $B$ 的提升。[Lean 源码 · 截断归纳与 Brauer 提升](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=404#L391)

### L416 labelChar_X_sub_C

设 $x_\chi$ 是乘法字符 $\chi$ 的命名单位。在线性标签 $P=X-x_\chi$ 情形，标签字符只取秩一。秩一上 Möbius 值为 $-1$，且与 $\mathbf1$ 的 Hall 乘积在首个非零秩保持原值。于是 $C_{\theta_{x_\chi}}$ 在此秩等于 $-\chi$，再乘 $\tau_P$ 的符号 $(-1)^1$ 得 $\chi(g)$。秩一时 $g=\det g$，所以这正是行列式字符的秩一部分。[Lean 源码 · 计算秩一标签](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=424#L414)

### L429 IsLabel.exists_eq_prod_of_splits

设标签 $c$ 的每个根 $x$ 都满足 $x^{|k|}=x$。对任一首一不可约因子 $P$，其根的 Frobenius 轨道长为 $\deg P$，固定条件使该长度整除 $1$。故所有因子都是 $X-a_i$。又因 $c(0)\ne0$，各 $a_i$ 非零，可用字符命名双射选出 $\chi_i$ 使 $a_i=x_{\chi_i}$。按 $\deg c=r$ 为这些因子编号，得到所需乘积。[Lean 源码 · 按不可约因子分解](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=433#L427)

### L435 rankPart_labelChar

每个不可约因子 $P$ 对应的 $\tau_P$ 集中于秩 $\deg P$。Hall 乘积沿稳定子空间与商配对，两者维数相加为总维数，因此纯秩相乘时秩相加。因各因子次数之和为 $r$，$\Xi_c$ 集中在秩 $r$，切出此分量保持原函数。[Lean 源码 · Hall 乘积的秩检查](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=439#L435)

### L441 skew_greenTau_labelChar_eq_zero

设 $\tau_P$ 对应不可约标签 $P$，$d=\deg P$。因 $\tau_P$ 尖型，其倾斜算子 $\operatorname{skew}(d,\tau_P,-)$ 满足 Hall 乘积的导数公式。如果 $P\nmid c$，则 $P$ 与 $c$ 的每个因子不同。相同秩的单因子由 Green 正交性给出零，不同秩的单因子由纯秩与尖型性给出零，秩零单位也被消去。因此倾斜算子消去整乘积 $\Xi_c$。[单因子正交性](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FGreenTau.lean#l71-rankinner_greentau) · [Lean 源码 · 展开倾斜算子](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=443#L441)

### L445 rankInner_labelChar_mul_constOne

若 $c(1)\ne0$，其每个不可约因子 $P$ 都满足 $P(1)\ne0$。对 $\langle\Xi_c,A*\mathbf1\rangle_r$ 逐因子使用 Hall 乘法的伴随关系，把第一项的 $\tau_P$ 移为第二项的倾斜算子。由导数公式和 $\operatorname{skew}(d,\tau_P,\mathbf1)=0$，每一步只作用到 $A$ 的一侧，保留右因子 $\mathbf1$。归纳结束时只剩秩零，此时 $\mathbf1$ 的值为 $1$，所以结果为 $\langle\Xi_c,A\rangle_r$。[Lean 源码 · 按因子使用伴随和常数消失](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=447#L445)

### L453 rankInner_labelChar

设 $c,c'$ 都是次数 $r$ 的标签。若 $r=0$，两个标签都是 $1$，内积为 $1$。否则取 $c$ 的不可约因子 $P$，写 $c=P b$。Hall 伴随关系将 $\langle\Xi_c,\Xi_{c'}\rangle_r$ 改写为用 $\Xi_b$ 与 $\operatorname{skew}(\deg P,\tau_P,\Xi_{c'})$ 配对。若 $P\nmid c'$，L441 使内积为零。

若 $P\mid c'$，写 $c'=P b'$。由于标签平方自由，$P\nmid b'$，故导数公式中作用到 $\Xi_{b'}$ 的项为零。作用到 $\tau_P$ 的项由 $\langle\tau_P,\tau_P\rangle_{\deg P}=1$ 给出秩零单位，留下 $\Xi_{b'}$。归纳得到 $\langle\Xi_b,\Xi_{b'}\rangle=1$ 当且仅当 $b=b'$，其余为零。这等价于所求的 $\langle\Xi_c,\Xi_{c'}\rangle_r=\mathbf1_{c=c'}$。[Lean 源码 · 伴随、平方自由性及归纳](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=459#L449)

### L466 IsLabel.isIrrChar_labelChar

设 $c$ 是次数 $n$ 的标签。每个 $\tau_P$ 由 Brauer 根和逐点乘 $\mu$、作与 $\mathbf1$ 的 Hall 乘积，再取秩和符号得到。L392 和 L328 给出其整系数虚字符提升，L302 给出这些因子的乘积提升。对底域取见证时选取平凡域扩张，于是 L291 使 $\Xi_c$ 在 $\mathrm{GL}_n(k)$ 上成为整系数虚字符。

由 L453，其字符内积范数平方为 $1$。将它按不可约字符展开，系数为整数，平方和为 $1$，因此只有一个系数是 $1$ 或 $-1$。单位元处的值依 Green 次数公式非负，排除负号。所以 $\Xi_c$ 是不可约字符。[Green 次数公式](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FLabelDegree.lean#l35-labelchar_degree_bounds) · [Lean 源码 · 乘积提升与不可约性判据](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=473#L462)

### L478 lift_labelChar_self

在 $k'/k=k/k$ 中，Galois 群平凡。秩 $r$ 的 $\Xi_c$ 由 L466 是真正字符，因此在该秩由 L277 取得自然数系数的共同提升。L435 说明它集中在该秩，故用 L284 补齐所有秩。[Lean 源码 · 平凡扩张的自然数系数提升](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=480#L475)

### L482 skew_detChar_labelChar_eq_zero

若 $c(x_\chi)\ne0$，则线性多项式 $X-x_\chi$ 不整除 $c$。先用 L416 将秩一行列式字符识别为该线性标签的字符，再用 L441 得倾斜算子为零。[Lean 源码 · 化为线性因子不整除](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=484#L482)
