# Bessel 子群的中间酉块

在双曲列、正定中间块 $X_0$、末列 $z$ 和双曲对偶列的分解下，$\mathcal H$ 固定 $X_0$ 之外的标准列。以下给出中间块的嵌入，并用它分解 Bessel 子群的任一元素。 [数学证明 · 用分解移出 Bessel 积分中的固定酉算子](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBessel%2FBesselNormInvariance.lean#l15-isbesselfunctionenorm_integral_bessels_mul)

### L17 toBesselH

给定 $u\in U(X_0)$，由 $\iota(u)$ 在 $X_0$ 上按 $u$ 作用，在其他各块取恒等。$X_0$ 与其他块正交，故这个块对角矩阵保持全空间的 Hermitian 形式。相乘时只需在中间块相乘，所以 $\iota$ 是群同态。 [Lean 源码 · 将中间酉矩阵与其余单位块拼接](/?file=src%2FLib%2FAdelic%2FPoincare%2FMiddleGroupEmbedding.lean&view=source&end=20#L14)

### L24 toBesselH_mem

$\mathcal H$ 的固定列条件要求不属于 $X_0$ 的标准列保持原样。$\iota(u)$ 在这些列上为恒等，因此属于 $\mathcal H$。 [Lean 源码 · 验证嵌入矩阵固定指定各列](/?file=src%2FLib%2FAdelic%2FPoincare%2FMiddleGroupEmbedding.lean&view=source#L24)

### L26 exists_toBesselH_eq

设 $h\in\mathcal H$ 且参数 $N$ 是单位。由于固定部分包含双曲列和末列 $z$，其 Gram 矩阵可逆。对 $x\in X_0$ 和固定部分的 $v$，有 $\langle v,hx\rangle=\langle hv,hx\rangle=\langle v,x\rangle=0$。因此 $hx$ 仍在 $X_0$。$h^{-1}$ 也固定同样的部分，所以限制在 $X_0$ 是可逆的，并保持其单位形式。取这个酉块为 $u$，则 $h=\iota(u)$。 [Lean 源码 · 用固定列与保持形式的等式读出唯一可能的中间块](/?file=src%2FLib%2FAdelic%2FPoincare%2FMiddleGroupEmbedding.lean&view=source&end=30#L26)

### L32 exists_besselU_mul_toBesselH

$s\in\mathcal S$ 的乘积分解给出 $s=u h$，其中 $u\in\mathcal U$，$h\in\mathcal H$。上一条将 $h$ 写成某个中间酉元的嵌入，所以 $s=u\iota(g)$。 [Bessel 子群的乘积分解条件](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean#l184-mem_bessels) · [Lean 源码 · 把紧因子改写成中间酉块](/?file=src%2FLib%2FAdelic%2FPoincare%2FMiddleGroupEmbedding.lean&view=source&end=34#L32)
