# Crystalline representations with bounded weights

### L14 periodTensorMap_injective

The two maps in $A_{\max}\to B^+\to B_{\mathrm{cris}}$ are injective by `injective_Amax_BPlus` and `injective_BPlus_Bcris`. Their composite is an injective $\mathbb Z_p$-linear map. Since $T$ is flat over $\mathbb Z_p$, the functor $-\otimes_{\mathbb Z_p}T$ preserves this injection by `Flat.rTensor_preserves_injective_linearMap`. The resulting map is the scalar-extended `periodTensorMap`. [Lean source](/?file=src%2FLib%2FPadicHodge%2FLimit%2FLimitDefs.lean&view=source&end=16#L14)

### L20 IsCrystallineUpTo

The assertion that $\rho$ is crystalline with weights bounded by $h$ requires crystallinity of $\rho$ and the following condition for each coefficient embedding $\gamma$ and integer $k$. Whenever the corresponding Hodge–Tate jump has nonzero multiplicity, $0\le k\le h$. [Lean source](/?file=src%2FLib%2FPadicHodge%2FLimit%2FLimitDefs.lean&view=source&end=21#L20)

### L25 PadicRep

A `PadicRep` consists of a finite index type $m$ and a group homomorphism $\Gamma\to\operatorname{GL}_m(\overline{\mathbb Q}_p)$. Finiteness is part of the data. Topological hypotheses are supplied by the statements that use the structure. [Lean source](/?file=src%2FLib%2FPadicHodge%2FLimit%2FLimitDefs.lean&view=source&end=26#L25)

### L32 applyVec

Given a $\mathbb Z_p$-linear map $u$ and a fixed vector $v$, send $x\mapsto u(x)v$. Matrix–vector multiplication is $\mathbb Z_p$-linear in the matrix variable for a fixed vector. Composing with $u$ gives the linear map in the definition. [Lean source](/?file=src%2FLib%2FPadicHodge%2FLimit%2FLimitDefs.lean&view=source&end=33#L32)
