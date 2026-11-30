# 有界权重的晶体表示

### L14 periodTensorMap_injective

周期环映射 $A_{\max}\to B^+\to B_{\mathrm{cris}}$ 的两段分别由 `injective_Amax_BPlus` 和 `injective_BPlus_Bcris` 单射，故合成的 $\mathbb Z_p$-线性映射单射。由于假设 $T$ 在 $\mathbb Z_p$ 上平坦，张量函子 $-\otimes_{\mathbb Z_p}T$ 保持这个单射（`Flat.rTensor_preserves_injective_linearMap`）。所得映射就是系数扩张的 `periodTensorMap`。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FLimit%2FLimitDefs.lean&view=source&end=16#L14)

### L20 IsCrystallineUpTo

定义 $\rho$ 为权重至多 $h$ 的晶体表示，要求 $\rho$ 是晶体的，并且对每个系数嵌入 $\gamma$ 及整数 $k$，只要对应 Hodge–Tate 跳跃的重数非零就有 $0\le k\le h$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FLimit%2FLimitDefs.lean&view=source&end=21#L20)

### L25 PadicRep

一个 `PadicRep` 包含有限指标类型 $m$ 及群同态 $\Gamma\to\operatorname{GL}_m(\overline{\mathbb Q}_p)$。有限性作为字段提供，具体的拓扑条件由使用此结构的命题另行加入。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FLimit%2FLimitDefs.lean&view=source&end=26#L25)

### L32 applyVec

给 $\mathbb Z_p$-线性映射 $u$ 和固定向量 $v$，令 $x\mapsto u(x)v$。固定第二个变量后，矩阵乘向量的双线性映射在矩阵变量上仍 $\mathbb Z_p$-线性，与 $u$ 复合得到定义中的线性映射。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FLimit%2FLimitDefs.lean&view=source&end=33#L32)
