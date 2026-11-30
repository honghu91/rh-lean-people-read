# Tate 线上的三角关系和奇部分长度

### L17 add_conjGal_mem_evenClasses

设 $e\ne0$，$c$ 是系数为 $(O/\ell^\nu)(-e)$ 的局部常值 Selmer 余循环，允许在 $\ell$ 上、$S$ 及其共轭处有分歧，并在 $\mathrm{shaLocalSet}$ 上为零。圆分特征在复共轭下不变，所以 $c\circ\mathrm{conj}$ 仍是同一表示的余循环。允许的分歧集合对共轭封闭。$e\ne0$ 时，$\mathrm{shaLocalSet}$ 是 $\ell$ 上各分解群中的圆分核之并，也对共轭封闭。因此 $c+c\circ\mathrm{conj}$ 同样满足局部条件，且被共轭固定，属于偶类。 [偶类的定义](/proof/notes?file=src%2FNew%2FSelmer%2FCorepresentable.lean#l136-evenclasses) · [Lean 源码](/?file=src%2FNew%2FSelmer%2FTateTwistSteps.lean&view=source&end=23#L15)

### L28 hasTriangleCost_tateTwist

给定三角素数及 Tate 线上的余循环模 $Z$，记 $\xi(g)=\chi_\ell(g)^{-e}$、$d(g)=\xi(g)-1$ 和 $C=\ell^h$。假定 $Z$ 中的余边界都被 $d(\gamma)$ 消去。取 $\mathrm{shaLocalSet}$ 为检测集。对在检测集上为零的余循环 $z$，比较 $\tau_i$ 与 $(\tau_i^c)^{-1}$：辅助惯性上 $\xi=1$，故两处取值之差就是偶和 $z+z\circ\mathrm{conj}$ 在 $\tau_i$ 的值。配对的 Frobenius 固定 $\ell^\nu$ 次单位根，故模 $\ell^\nu$ 有同样的换算。若较早的惯性值成对相等，且较早同型的 Frobenius 值也成对相等，则偶和满足三角步的假设。因此在当前同型指标 $j$，$C$ 消去配对的惯性值之差。 [三角素数条件](/proof/notes?file=src%2FNew%2FSelmer%2FCorepresentable.lean#l152-isprimetriangle) · [惯性与 Frobenius 的圆分作用](/proof/notes?file=src%2FNew%2FSelmer%2FCorepresentable.lean#l178-isnewplacescycinv_withconjinv) · [Lean 源码 · 用偶和验证三角步](/?file=src%2FNew%2FSelmer%2FTateTwistSteps.lean&view=source&end=40#L25)

第一个长度代价来自将 $Z$ 中的余循环限制到检测集。满足 $\ell$ 上晶体关系的余循环在该集合上为零，故这项代价至多为晶体关系引起的相对长度。在选定的分解群，Tate 扭转的晶体余循环消失引理给出相应的单点关系。检测元素在表示中作用为恒等，余循环恒等式于是把消失性传到所有共轭分解群。 [Tate 扭转的晶体余循环消失引理](/proof/notes?file=src%2FLib%2FPadicHodge%2FBlochKato%2FBlochKato.lean#l117-cryscocyclesapply_eq_zero_of_cyclotomicgp) · [Lean 源码 · 晶体关系控制检测集](/?file=src%2FNew%2FSelmer%2FTateTwistSteps.lean&view=source&end=50#L41)

对于第二个长度代价，设子模 $S$ 中的余循环在检测集和全部辅助惯性上为零，并满足同型 Frobenius 的配对等式。辅助惯性消失使这些余循环在所有非 $\ell$ 位点无分歧。若 $e=0$，它们直接属于 $\operatorname{Sha}_{\rm odd}$，因为零扭转时没有符号条件。若 $e\ne0$，映射 $z\mapsto z\circ\mathrm{conj}-z$ 的像属于 $\operatorname{Sha}_{\rm odd}$。若 $z$ 落入核，则 $z\circ\mathrm{conj}=z$。Frobenius 配对等式给出偶和 $2z$ 在同型 Frobenius 上为零。把三角素数的余边界条件用于这个偶和，该条件再对输入加倍，得到

$$
d(\gamma)\,4z(g)=d(g)\,4z(\gamma).
$$

左侧给出 $S$ 中的一个余边界，应用余边界消去假设，得 $4d(\gamma)^2z=0$。由 $4d(\gamma)^2\mid C$，上述映射的核包含在 $S[C]$ 中。$S/S[C]$ 是 $S$ 模去映射核所得商的商，而后者嵌入 $\operatorname{Sha}_{\rm odd}$。故第二个长度代价至多 $\operatorname{length}(\operatorname{Sha}_{\rm odd})$。合并两项并用假设的上界即得三角成本界。 [检测集的定义](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean#l91-shalocalset) · [奇部分的定义](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean#l96-shaodd) · [Lean 源码 · 余长度注入奇部分](/?file=src%2FNew%2FSelmer%2FTateTwistSteps.lean&view=source&end=60#L50)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FTateTwistSteps.lean&view=source&end=60#L28)
