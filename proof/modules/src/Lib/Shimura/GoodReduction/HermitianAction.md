# Hermitian 作用、正规化平移与乘法核

### L20 IsHermitianAction

条件包括 $R$ 的作用保持格，$B$ 共轭对称且对非零向量正定，$\bar a$ 的作用是 $a$ 的伴随，Riemann 形式 $E$ 在格上取整数值，以及 $\bar\beta=1-\beta$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FHermitianAction.lean&view=source&end=26#L20)

### L31 类型类实例 L31

若 $\bar a=0$，再取共轭得到 $a=0$。因此 $a\ne0$ 给 $\bar a\ne0$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FHermitianAction.lean&view=source#L31)

### L34 action_comm

交换环中 $rs=sr$，对该等式施以环同态 $F$，其乘法是自同态的复合。对 $x$ 求值即得两种作用顺序相同。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FHermitianAction.lean&view=source#L34)

### L37 action_injective

设 $a\ne0$。由于整环 $R$ 是有限生成的 $\mathbb Z$ 模，代数性引理 `exists_smul_eq_mul` 给出 $b\in R$ 和非零整数 $k$，使 $ab=k\cdot1$。若 $F(a)x=F(a)y$，施以 $F(b)$，利用 $F$ 保持乘法和整数标量得 $kx=ky$。$k$ 在复数中非零，故 $x=y$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FHermitianAction.lean&view=source&end=38#L37)

### L41 action_isInvertible

L37 给 $F(a)$ 单射。有限维复空间的单射自同态也是满射，由 `ofInjectiveEndo` 得线性同构。有限维空间中它给连续线性同构，从而原自同态可逆。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FHermitianAction.lean&view=source&end=42#L41)

### L48 IsHermitianAction.multiplier

用 `canonicalMultiplier` 将 $x$ 送到 $\exp(\pi i\,E(F(\beta)x,x))$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FHermitianAction.lean&view=source#L48)

### L52 IsHermitianAction.normShift

先用 $B$ 的 theta 扭曲平移，再乘 L48 给出的指数值的逆。这个指数处处非零，故正规化有定义。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FHermitianAction.lean&view=source#L52)

### L56 IsHermitianAction.divLattice

把格 $L$ 的加法子群沿 $F(a)$ 拉回。所得元素正是满足 $F(a)y\in L$ 的 $y$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FHermitianAction.lean&view=source#L56)

### L59 IsHermitianAction.MulKernel

因 $F(a)$ 保持 $L$，有 $L\subseteq F(a)^{-1}(L)$。取商 $F(a)^{-1}(L)/L$，即环面 $V/L$ 上乘 $a$ 的核。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FHermitianAction.lean&view=source#L59)

### L62 IsHermitianAction.map_divLattice_mem

$z$ 作为拉回格的元素，自带 $F(a)z\in L$ 的条件，直接取该条件。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FHermitianAction.lean&view=source#L62)

### L65 IsHermitianAction.out_mem_iff_eq_zero

所选代表 $z.\mathrm{out}$ 的商类为 $z$。商类为零当且仅当代表属于被模掉的 $L$，由 `eq_zero_iff`。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FHermitianAction.lean&view=source&end=66#L65)

### L74 IsHermitianAction.riemannForm_beta

由伴随性，$B(F(\beta)u,w)=B(u,F(\bar\beta)w)$。代入 $\bar\beta=1-\beta$，再取给出 Riemann 形式的虚部，得到 $E(F(\beta)u,w)=E(u,w)-E(u,F(\beta)w)$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FHermitianAction.lean&view=source&end=75#L74)

### L77 IsHermitianAction.isAppellHumbert

由共轭对称性，$B$ 的实部对称。L74 给出 Riemann 形式的伴随等式。又 $F(\beta)$ 保持格，故 $E(F(\beta)l,m)$ 对格中的 $l,m$ 取整数值。应用规范乘子的引理，推出 Appell–Humbert 条件。 [规范乘子的 Appell–Humbert 条件](/proof/notes?file=src%2FLib%2FShimura%2FComplexTheta%2FCanonicalMultiplier.lean#l45-isappellhumbert_canonicalmultiplier) · [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FHermitianAction.lean&view=source&end=78#L77)

### L80 IsHermitianAction.riemannPhase_eq_one

由伴随性，$E(F(a)x,y)=E(x,F(\bar a)y)$。第二个输入在 $L$，而 $x$ 在对偶格，所以这个值为整数。相位是 $\exp(2\pi i E(F(a)x,y))$，故为 $1$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FHermitianAction.lean&view=source&end=82#L80)

### L84 IsHermitianAction.multiplier_eq_exp

`IsAppellHumbert.sub_eq_riemannForm` 将指数 $\pi iE(F(\beta)x,x)$ 写成
$\bigl(B(F(\beta)x,x)-B(x,F(\beta)x)\bigr)/2$。
由伴随性，第一项为 $B(x,F(\bar\beta)x)$，且 $F(\beta)+F(\bar\beta)=1$。故指数等于 $B(x,F(\bar\beta)x)-B(x,x)/2$，取指数函数即得等式。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FHermitianAction.lean&view=source&end=85#L84)

### L87 IsHermitianAction.nsmul

因 $m>0$，乘以 $m$ 保持 $B$ 的共轭对称与正定。它也保持伴随等式，且新的 Riemann 形式为原来的 $m$ 倍，故仍在格上取整数。作用保持格及 $\bar\beta=1-\beta$ 的条件原样适用，得到乘倍后的 Hermitian 作用。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FHermitianAction.lean&view=source&end=88#L87)

### L94 IsHermitianAction.card_mulKernel

设 $a\ne0$，并设 $L$ 是满秩格。$F(a)$ 保持 $L$，由 L37 又为单射。格指数公式给出 $[F(a)^{-1}L:L]=\det F(a)\,\overline{\det F(a)}$，即 L59 所述商的基数。 [满秩格的拉回指数公式](/proof/notes?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean#l107-relindex_comap_lattice) · [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FHermitianAction.lean&view=source&end=95#L94)

### L97 IsHermitianAction.类型类实例 L97

L37 使线性自同态的行列式非零，故 L94 的乘积非零。由商的指数非零，`AddSubgroup.fintypeOfIndexNeZero` 给出有限类型结构。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FHermitianAction.lean&view=source&end=99#L97)

### L104 IsHermitianAction.normShift_sum_eq_char_smul

记 $N_z$ 为正规化平移，$\xi$ 为乘法核上的加法特征标。设所有 $l\in L$ 都满足 $N_{F(a)l}f=f$，并令 $s=\sum_k\xi(-k)N_{F(a)k.\mathrm{out}}f$。当 $z,z'\in L$ 时，正规化平移复合律与 L80 给出 $N_zN_{z'}=N_{z+z'}$。相位为一，因为 $L$ 包含于对偶格，且 $F(\bar\beta)$ 保持 $L$。故对 $v\in F(a)^{-1}L$，将其换为 $v+l$ 不改变 $N_{F(a)v}f$。 [正规化平移的复合律](/proof/notes?file=src%2FLib%2FShimura%2FComplexTheta%2FCanonicalMultiplier.lean#l54-isappellhumbertnormalizedshift_normalizedshift)

把 $N_{F(a)y}$ 施给求和式。在每一项中，两个平移的参数都在 $L$，所以复合为 $N_{F(a)(y+k.\mathrm{out})}$。把和按 $k'=[y]+k$ 重编号。由代表独立性，平移项变成用 $k'.\mathrm{out}$ 的项。特征满足 $\xi(-k)=\xi([y])\xi(-k')$。提出共同因子 $\xi([y])$，剩下的和正是 $s$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FGoodReduction%2FHermitianAction.lean&view=source&end=111#L104)
