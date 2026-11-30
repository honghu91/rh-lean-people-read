# 局部 Hecke 特征与有限惯性作用

### L19 JumpsRelAt.congr

展开跳跃关系。每个允许的局部嵌入 $a$ 与 $g\in G_\ell$，用于读取 $J$ 的复嵌入是把 $a$ 的限制先经 $g^{-1}$ 再经 $\iota_\ell^{-1}$。由于 $g^{-1}$ 保持 $\ell$ 进范数，此嵌入诱导的素位与 $a$ 限制诱导的相同。由 $A$ 在 $E$ 上诱导的素位唯一性，这是 $w$。故可在此嵌入处用假设把 $J$ 换成 $J'$，然后使用原跳跃关系。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCharacters%2FLocalCharacters.lean&view=source&end=23#L19)

### L29 isFiniteTypeAt_char

从惯性像的有限集合中去掉 $1$，仍为闭集。把补集沿连续的 $\mu$ 拉回，得单位元邻域，其中惯性元素的像均为 $1$。这给出 $\ell$ 在 $A$ 为单位时的有限型条件。对每个允许的 $\ell$ 进嵌入，将 $\mu$ 限制到分解群，并用 `PadicPlaceEmbedding.isWeilPair_zero_iff` 把近单位元的惯性条件改写为指数零的 Weil 条件。由 `isPotCrys_of_unramified_char`，标量表示潜在晶，其跳跃与平凡表示相同，且 $X-\mu(s)$ 对每个允许的 Weil 对消去线性 Frobenius。平凡秩一表示只有一个零权跳跃，由 `hasJumps_of_cyclotomicGp_zpow` 取指数零。远离 $\ell$ 时，矩阵已是标量 $\mu(s)$，直接代入也被该一次多项式消去。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCharacters%2FLocalCharacters.lean&view=source&end=37#L29)

### L44 AvatarCompatAt

对每个在 $w$ 上方的 $A$，要求秩一 $\ell$ 进 avatar 有限型，且在嵌入处的唯一跳跃是无穷型指数的负值。若 $m\le1$ 且 $s^{-1}$ 诱导剩余域上的 $q_w^m$ 次幂 Frobenius，还要求存在局部元 $x$，其赋值为 $\exp(-m)$，Artin 像是 $s$ 的类，而且 $X-\iota_\ell(\theta(\operatorname{locIdele}_w x))$ 在 $A$ 消去 $s$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCharacters%2FLocalCharacters.lean&view=source&end=47#L44)

### L51 AlgHeckeChar.avatar_frob

由 `exists_localArtin_eq` 取赋值为 $\exp(-1)$ 的 $z$，其局部 Artin 像是给定几何 Frobenius 的类。因为 $w$ 不在 $\ell$ 上方，`AlgHeckeChar.avatar_localArtin` 将 avatar 值化为 $\iota_\ell(\theta(\operatorname{locIdele}_w z))$。非分歧条件说明局部单位上的值平凡，因此它等于在同赋值的选定素元处的值。这正是所述 Hecke 系数的像。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCharacters%2FLocalCharacters.lean&view=source&end=54#L51)

### L56 AlgHeckeChar.eventually_avatar_frob

`eventually_unramified` 给出除有限多个素位外 $\theta$ 非分歧。$\ell$ 所在的素位也只有有限多个。用 `eventually_mostFrobenii` 将这两个条件合为 Frobenius 滤子上的最终条件，再逐个应用 L51。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCharacters%2FLocalCharacters.lean&view=source&end=58#L56)

### L63 avatarCompatAt_of_type_eq_zero

固定 $A$ 在 $w$ 上方。对惯性元素 $s$，用 `exists_localArtin_eq` 取阶零的局部元 $x$，即局部单位，使它的 Artin 像为 $s$ 的类。由于所有诱导 $w$ 的无穷型指数都为零，`AlgHeckeChar.avatar_localArtin` 给 avatar 值为 $\theta$ 在将 $x$ 放在 $w$ 分量、其余分量取 $1$ 所得的有限伊代尔上的值经 $\iota_\ell$ 的像。局部单位嵌入有限阿代尔单位的紧子群。该群模 $\theta$ 的开核的像有限，由 `finite_quotient_image_of_isCompact`。因此 avatar 的惯性像有限。对其应用 L29，得到有限型、单一零跳跃及消去多项式。L19 允许在诱导 $w$ 的嵌入上把零跳跃改写为所要求的无穷型之负，因为该指数在这些嵌入处为零。

给定 $s,m$ 为定义允许的 Frobenius 数据时，`exists_localArtin_eq` 直接给赋值及 Artin 像正确的局部元 $x$。再由 `AlgHeckeChar.avatar_localArtin` 识别消去多项式的常数项，即得 `AvatarCompatAt`。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCharacters%2FLocalCharacters.lean&view=source&end=69#L63)

### L74 AvatarCompatAt.sphericalClause_of_unramified

固定一个 $A$ 并使用 `AvatarCompatAt` 的有限型与跳跃条件。对惯性取 $m=0$，所得局部元为单位。因 $\theta$ 在 $w$ 非分歧，该单位的特征值为 $1$。这样 $X-1$ 消去每个惯性元素，`isGoodAt_iff` 便给出好约化。对几何 Frobenius 取 $m=1$，所得局部元与选定素元同赋值，特征值相同，故定义中的消去多项式就是所给 $X-\iota_\ell(\operatorname{heckeCoeff}(\theta,w))$。结合原跳跃条件即为球面条件。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCharacters%2FLocalCharacters.lean&view=source&end=80#L74)
