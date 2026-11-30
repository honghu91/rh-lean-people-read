# 等变的单位定理与对数函数的独立性

### L22 linearIndependent_sUnit_log

为每个 $v\in S$ 选一个 $S$ 单位 $u_v$，使它在 $v$ 的赋值为某个固定非平凡幂，在 $S$ 的其他处为 $1$。这可对单坐标指数向量应用 `exists_valuation_eq_exp_mul`。取测试点 $(u_v,0)$。无穷处的其余测试点取基本单位配整数 $0$，另对 Dirichlet 定理选定的无穷处 $w_0$ 取 $(1,1)$。以测试点作行、$M$ 作列组成方阵。

有限处那一块是对角阵，且对角非零，因为各 $M_v$ 恰在 $v$ 单位上消失。无穷处测试点在每个有限处为单位，故左下块为零。在无穷处块中，基本单位的行给对数值，$(1,1)$ 的行全为 $1$。把每列乘该处的重数后，`finrank_mul_regulator_eq_det` 给行列式的绝对值为 $[K:\mathbb Q]$ 乘调节子，故非零。列的重数也非零，所以原无穷处块可逆。整块上三角矩阵有非零行列式，故若 $M$ 有线性关系，在这些测试点求值即迫使全部系数为零。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FEquivariantUnits.lean&view=source&end=34#L22)

### L41 PlaceAboveS.bijective_orbits

对 $K$ 的 $N$ 上方有限处，用给定的 $A_v$ 作为代表，对无限处用限制映射的满射选一个上方处。$G$ 的作用保留有限和无限两分支。有限分支中，若选定的两个处在同一轨道，则它们在 $K$ 下方相同，因为 $G$ 固定 $K$，而下方的处唯一。无限分支中同理，因为限制到 $K$ 在 Galois 轨道上恒定，故整个映射单射。

任一个 $N$ 上方的有限赋值环都因对 $N$ 的赋值小于 $1$ 而在 $K$ 上非平凡，因而有底处。$G$ 在该底处上方的各处上传递，故其轨道有选定代表。任一无限处按限制取底处，同一底处上的无限处也构成一个轨道，这里用 `toAlgAut_surjective` 将通常自同构群的传递性转回 $G$。这给满射。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FEquivariantUnits.lean&view=source&end=50#L41)

### L57 dirichlet_fixedSUnits

令 $F=\Omega^Q$、$S$ 为 $F$ 的 $N$ 上方有限处。L41 将轨道集合 $X$ 与 $S$ 和 $F$ 的无限处的不交并对应。将 $F$ 的 $S$ 单位送进 $\Omega$，由 `ofBase_mem_sUnits` 进入固定的 $N$ 单位群 $E$。反过来，每个 $Q$ 固定单位来自 $F^\times$，而上述判据保证它是 $S$ 单位，故此映射满射。$S$ 单位定理给有限生成以及秩 $|X|-1$。因此 $E$ 有限生成，且 $E\times\mathbb Z$ 的秩至多 $|X|$。

对有限处的轨道 $z$，取成员 $A$，定义 $\Lambda_z(y,n)$ 为 $y$ 在 $A$ 处按 $K$ 归一化的有理阶，视作实数。对无限处代表 $w$，取 $\log|y|_w+n$。两个量均加法，并且把处按 $g$ 搬运等价于把 $y$ 按 $g^{-1}$ 搬运。由于 $y$ 被 $Q$ 固定，取值与轨道代表无关，同时得到所需的 $G/Q$ 等变性。把这些函数拉回到 $F$ 的 $S$ 单位及整数对上。有限处的取值恰在局部单位上为零，无限处的取值是 $F$ 上的对数加 $n$。L22 给拉回后的族线性独立，故原族也线性独立。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FEquivariantUnits.lean&view=source&end=81#L57)
