# 局部 Galois 嵌入与分解群表示

### L15 GalRep

取从 $\operatorname{Gal}(\Omega/E)$ 到 $\operatorname{GL}_m(\overline{\mathbb Q}_\ell)$ 的群同态作为表示类型，连续性可以在使用时另行要求。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FLocalEmbedding.lean&view=source#L15)

### L19 PadicPlaceEmbedding

在 `OverGp` 指定的分解群同态之上，给出环嵌入 $e:\Omega\to\overline{\mathbb Q}_\ell$。要求它拉回局部整数环为 $A$，与分解群作用等变，并使分解群开嵌入到局部 Galois 群，像为逐点固定 $e(E)$ 的子群。这些条件由 `InducesPlace` 统一表达。 [嵌入诱导位点及局部群作用的条件](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean#l116-inducesplace) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FLocalEmbedding.lean&view=source&end=20#L19)

### L26 decompRep

先沿分解群的包含限制 $r$，再用 `matrixRep` 把矩阵同态变成其在列向量上的线性表示。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FLocalEmbedding.lean&view=source#L26)

### L30 IsGoodAt

当 $\ell$ 在 $A$ 的赋值为 $1$ 时，要求每个惯性元素 $s$ 都满足 $r(s)=1$，即惯性作用平凡。另外，沿每个 `PadicPlaceEmbedding` 所给嵌入，相应的分解群表示须为晶体。 [晶体表示的固定周期张成条件](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean#l49-iscrystalline) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FLocalEmbedding.lean&view=source&end=31#L30)

### L35 IsFiniteTypeAt

当 $\ell$ 的赋值为 $1$ 时，要求存在单位元的邻域，其中每个惯性元素 $s$ 都满足 $r(s)=1$。沿每个相应的 $\ell$ 进位点嵌入，分解群表示还须潜在晶体。 [潜在晶体表示的固定周期条件](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean#l81-ispotcrys) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FLocalEmbedding.lean&view=source&end=36#L35)

### L40 PolyKillsAt

当 $\ell$ 在 $A$ 的赋值为 $1$ 时，要求算子多项式 $P(r(s))=0$。另外，沿每个诱导 $A$ 的局部嵌入，对每个可使 $s$ 与指数 $k$ 组成 Weil 对的见证，要求分解群表示满足 `IsKilledBy`。 [Weil 对上的多项式消去条件](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FDefs.lean#l113-iskilledby) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FLocalEmbedding.lean&view=source&end=42#L40)

### L46 JumpsRelAt

给定诱导 $A$ 的嵌入 $e$，及与 $g\in G_\ell$ 的作用逐点相同的 $\gamma$，取复嵌入 $\iota_\ell^{-1}\circ g^{-1}\circ e|_E$。对每个整数 $u$，要求关系 $R$ 按此顺序联系给定多重集在 $u$ 的计数与分解群表示在 $\gamma$ 的 Hodge–Tate 跳跃重数。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FLocalEmbedding.lean&view=source&end=48#L46)

### L52 HasJumpsAt

在 L46 中把关系 $R$ 取为相等，得到指定的多重集与实际跳跃在每个整数的重数相同。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FLocalEmbedding.lean&view=source#L52)

### L55 OccursIn

对两项重数 $m,n$，定义条件为 $m\ne0$ 蕴含 $n\ne0$。这只要求出现性沿此方向传递。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FLocalEmbedding.lean&view=source#L55)

### L59 SphericalClause

对每个在 $w$ 上方的 $A$，要求 L30 的非分歧与晶性条件、L46 的跳跃重数关系，并对每个其逆为 $q_w$ 次算术 Frobenius 的 $s$ 要求 L40 的多项式消去条件。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FLocalEmbedding.lean&view=source&end=60#L59)

### L67 PadicPlaceEmbedding.isFrob_iff

展开 `IsFrob`。分解群成员资格在两边已有，须比较的是对每个整元素的同余 $s(x)\equiv x^q$，模最大理想。嵌入 $e$ 和位点相容性保存整数条件与模最大理想条件，且 $e(sx)=j(s)e(x)$。因此局部同余蕴含 $A$ 上的同余。

反向先在 $e(\Omega)$ 上得到局部同余。`denseRange_emb_padicAlgCl` 给出该像稠密。局部整数环开闭，整数元素上差 $j(s)x-x^q$ 的范数小于 $1$ 是闭条件，因为在超度量空间中开球也是闭集，且此差连续。因此这个带整数前提的条件延到整个局部域，完成反向。 [代数闭包到局部代数闭包的嵌入具有稠密像](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FPadicDecomposition.lean#l91-denserange_emb_padicalgcl) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FLocalEmbedding.lean&view=source&end=72#L67)

### L74 PadicPlaceEmbedding.isWeilPair_zero_iff

`isWeilPair_zero_iff` 把指数零改写成局部剩余域上的恒等作用。用 L67 将它拉回 $A$ 的剩余域，正是 $s$ 属于惯性群。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FLocalEmbedding.lean&view=source&end=75#L74)

### L77 PadicPlaceEmbedding.cyclotomicGp_eq_cycChar

`InducesPlace` 给出 $e$ 的等变性，所以 $g$ 与 $j(g)$ 在嵌入前后的所有 $\ell$ 幂次单位根上以相同指数作用。由 `cycChar_eq_of_equivariant`，相应圆分特征标相等。 [圆分特征标在等变嵌入下保持](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean#l120-cycchar_eq_of_equivariant) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FLocalEmbedding.lean&view=source&end=78#L77)
