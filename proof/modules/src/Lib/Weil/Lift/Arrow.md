# 固定自守类型之间的 theta 提升及其伴随

记 $K$ 为从 $S$ 到 $T$ 的 theta 核，$\phi$ 为核的数据，$L_\phi$ 为其提升，$D_\phi$ 为交换两群后的提升。源形式类型记作 $e$，目标类型记作 $e'$。 [theta 提升的定义](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean)

### L19 formLift

在线性包含映射 $S$ 的快速衰减函数空间到所有函数、$T$ 的 $e'$ 型空间到所有函数上，各选一个线性左逆。把 $e$ 型输入先通过第一个左逆读为快速衰减输入，应用双线性提升，再用第二个左逆读为 $e'$ 型形式。这定义一个处处有值的双线性映射。当原输入和积分像都在要求的子空间上时，左逆返回它们各自携带的子空间值。 [Lean 源码 · 在双线性积分的输入和输出处复合左逆](/?file=src%2FLib%2FWeil%2FLift%2FArrow.lean&view=source&end=21#L17)

### L25 IsArrow

固定 $\phi$ 后，对任意 $e$ 型形式 $y$，要求其底层函数快速衰减，且积分提升 $L_\phi y$ 是 $e'$ 型形式。这两项正好保证双线性映射在这些输入上等于实际积分提升。 [Lean 源码 · 快速衰减与目标类型条件](/?file=src%2FLib%2FWeil%2FLift%2FArrow.lean&view=source#L25)

### L31 conjForm

若 $e'=\bar e$，逐点取复共轭把 $e$ 型形式送到 $e'$ 型形式。底层操作对复数标量半线性，由形式类型在共轭下的传递，可以将它限制成两个形式空间间的共轭线性映射。 [Lean 源码 · 将逐点共轭限制到形式子空间](/?file=src%2FLib%2FWeil%2FLift%2FArrow.lean&view=source&end=32#L29)

### L34 coe_conjForm

在底层函数上评估前述受限映射时，只读取逐点共轭 $\overline{y(g)}$。类型条件来自限制映射，故该底层等式直接由定义给出。 [Lean 源码 · 读出限制映射的底层函数](/?file=src%2FLib%2FWeil%2FLift%2FArrow.lean&view=source#L34)

### L41 IsEdge.isArrow

设无限处的向量 $\Phi$ 给双向边，有限向量 $f$ 在 Weil 数据的有限部分。先取固定 $f$ 的某对有限开子群 $K_0,L_0$。全局双群 Weil 作用在纯张量上拆为实作用和有限作用，故用 $\Phi\otimes f$ 提升时，目标右作用 $L_0$ 与源右作用 $K_0$ 分别给对应方向的层条件。 [固定有限向量的开子群](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FDatumLevel.lean#l12-exists_level_pairweil) · [Lean 源码 · 张量固定性给两个积分提升的层](/?file=src%2FLib%2FWeil%2FLift%2FArrow.lean&view=source&end=48#L41)

在正向半边，源核是零阶尖点核，故所有 $e$ 型形式快速衰减。半边的定理给出任一有层的相应提升具有类型 $e'$。在交换半边，用共轭类型 $\bar e'$ 与 $\bar e$ 重复同一推导，源在 $T$ 上而提升在 $S$ 上。两方向分别满足箭头的条件。 [双向边与半边的条件](/proof/notes?file=src%2FLib%2FWeil%2FLift%2FEdge.lean#l39-isedge) · [Lean 源码 · 各向使用半边在指定层上的保型结论](/?file=src%2FLib%2FWeil%2FLift%2FArrow.lean&view=source&end=48#L44)

### L55 IsArrow.eq_formLift_of_coe_eq

箭头假设保证每个 $e$ 型 $y$ 的底层函数在快速衰减空间中，故输入左逆返回这个 $y$ 在快速衰减空间中的值。若另一数据 $\phi'$ 的积分提升等于某个 $e'$ 型形式 $z$ 的底层函数，输出左逆就返回 $z$。因此 $z=\operatorname{formLift}(\phi',y)$。 [Lean 源码 · 依次利用两个包含映射的左逆恒等式](/?file=src%2FLib%2FWeil%2FLift%2FArrow.lean&view=source&end=57#L55)

### L63 IsArrow.coe_formLift

对箭头的数据 $\phi$，取 $z$ 为实际提升配上箭头给出的 $e'$ 类型证明。用上一条比较底层函数相等的形式，得双线性提升的底层函数正是 $L_\phi y$。 [Lean 源码 · 将保型证明附在实际积分像上](/?file=src%2FLib%2FWeil%2FLift%2FArrow.lean&view=source&end=64#L61)

### L68 IsArrow.formRep_formLift

设 $k,k'$ 分别在源、目标有限群中。对实际积分提升的等变公式，右平移目标等价于把 $y$ 在源端右平移 $k$，同时把 $\phi$ 替换为 $\omega(k,k')\phi$。左侧是 $e'$ 型形式，右侧的输入仍为 $e$ 型。用 L55 的底层相等判据，将实际积分等式提升到形式子空间。 [积分提升的双群等变性](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean#l73-thetakernellift_equivariant) · [Lean 源码 · 将等变式解释为形式空间内的等式](/?file=src%2FLib%2FWeil%2FLift%2FArrow.lean&view=source&end=70#L66)

### L72 IsArrow.formRep_formLift_of_eq_smul

若 $\omega(k,k')\phi=c\phi'$，代入等变式，并用 $\operatorname{formLift}$ 对数据复线性，把 $c$ 提到结果之外。于是目标右平移得到 $c$ 倍的以 $\phi'$ 提升源右平移的结果。 [Lean 源码 · 代入特征向量等式并移出标量](/?file=src%2FLib%2FWeil%2FLift%2FArrow.lean&view=source&end=74#L72)

### L80 IsArrow.integral_mul_formLift_swap

若同一数据在正向和交换方向都给箭头，则双方输入 $y,z$ 都快速衰减，且两侧形式提升就是实际积分。核的双积分可积，由 Fubini 交换源和目标积分，得到

$$
\int_{[T]} z(g)L_\phi y(g)\,dg=\int_{[S]}y(g)D_\phi z(g)\,dg.
$$

[核提升与下降的积分交换定理](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean#l117-thetakernelintegral_lift_eq_integral_descent) · [Lean 源码 · 以箭头提供的快速衰减条件应用积分等式](/?file=src%2FLib%2FWeil%2FLift%2FArrow.lean&view=source&end=82#L78)

### L87 IsArrow.inner_formLift_adjoint

交换方向的类型为共轭类型时，可在积的积分等式中取 $z=\bar x$。因 Petersson 内积对第一变量共轭线性，将等式两边取共轭，得到

$$
\langle L_\phi y,x\rangle_{[T]}
=\langle y,\overline{D_\phi\bar x}\rangle_{[S]} .
$$

两次共轭分别将输入 $x$ 和下降输出送到相应类型，所以这给出提升的伴随。 [Lean 源码 · 展开内积并将共轭移过积分](/?file=src%2FLib%2FWeil%2FLift%2FArrow.lean&view=source&end=89#L84)
