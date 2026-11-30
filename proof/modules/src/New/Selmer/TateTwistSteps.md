# Tate 线上的三角关系和奇部分长度

### L17 add_conjGal_mem_evenClasses

设 $e\ne0$，$c$ 是系数为 $(O/\ell^\nu)(-e)$ 的 Selmer 余循环，且在 $\mathrm{shaLocalSet}$ 上为零。圆分特征在复共轭下不变，所以 $c\circ\mathrm{conj}$ 仍是同一表示的余循环。允许的分歧集合对共轭封闭，$\mathrm{shaLocalSet}$ 在 $e\ne0$ 时是 $\ell$ 上分解群中圆分核的并，也对共轭封闭。因此 $c+c\circ\mathrm{conj}$ 同样满足局部条件，且被共轭固定，属于偶部分。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FTateTwistSteps.lean&view=source&end=23#L15)

### L28 hasTriangleCost_tateTwist

给定三角素数及 Tate 线上的余循环模 $Z$。记 $\xi(g)=\chi_\ell(g)^{-e}$、$d(g)=\xi(g)-1$ 和 $C=\ell^h$。假定 $Z$ 中的余边界都被 $d(\gamma)$ 消去。选 $\mathrm{shaLocalSet}$ 作为相对长度判据中的检测集。对属于非零型 $e$ 的位置，配对的惯性元素是 $\tau_j$ 与 $(\tau_j^c)^{-1}$。因为惯性处 $\xi=1$，两值之差等于偶和在 $\tau_j$ 上的值。在模 $\ell^\nu$ 中，配对 Frobenius 也有相同的换算，因为它们固定 $\ell^\nu$ 次单位根。于是较早配对的等式使偶和满足三角假设，得到当前惯性值之差被 $C$ 消去。 [Lean 源码 · 用偶和验证三角步](/?file=src%2FNew%2FSelmer%2FTateTwistSteps.lean&view=source&end=40#L25)

第一个长度代价对应 $Z$ 在检测集上的限制。满足 $\ell$ 上晶体关系的余循环在该集合上为零，故代价至多晶体关系引起的相对长度。在选好的分解群内，这是因为 Tate 线的晶体余循环在指定惯性或圆分核上消失，故可用单点关系。对其他共轭分解群，余循环公式把消失性传过去，使用检测元素在表示中作用为恒等。 [Lean 源码 · 晶体关系控制检测集](/?file=src%2FNew%2FSelmer%2FTateTwistSteps.lean&view=source&end=50#L41)

对于第二个长度代价，设子模 $S$ 在检测集和全部辅助惯性上为零，并满足指定的 Frobenius 配对。由辅助惯性消失，这些余循环在所有非 $\ell$ 位点非分歧。若 $e=0$，它们已属于 $\operatorname{Sha}_{\rm odd}$ 的定义，此次数无需加符号条件。若 $e\ne0$，映射 $z\mapsto z\circ\mathrm{conj}-z$ 的像属于 $\operatorname{Sha}_{\rm odd}$。若 $z$ 落入核，它是偶的，且其偶和 $2z$ 满足三角素数结论的 Frobenius 零条件，从而

$$
d(\gamma)\,2z(g)=d(g)\,2z(\gamma).
$$

左侧是 $S$ 中的一个余边界，再用余边界消去假设，得 $2d(\gamma)^2 z=0$。三角素数条件给 $4d(\gamma)^2\mid C$，所以核落在 $C$-挠子模。第二个长度代价因此至多 $\operatorname{length}(\operatorname{Sha}_{\rm odd})$。两段相加即得所需的三角成本界。 [Lean 源码 · 余长度注入奇部分](/?file=src%2FNew%2FSelmer%2FTateTwistSteps.lean&view=source&end=60#L50) · [检测集和奇部分的定义](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean#l91-shalocalset "从这组定义或引理的第一条中文小节开始")

[Lean 源码](/?file=src%2FNew%2FSelmer%2FTateTwistSteps.lean&view=source&end=60#L28)
