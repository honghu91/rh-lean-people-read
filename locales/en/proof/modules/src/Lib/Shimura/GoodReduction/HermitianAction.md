# Hermitian actions, normalized translations, and multiplication kernels

### L20 IsHermitianAction

The action of $R$ preserves the lattice. The form $B$ is conjugate symmetric and positive definite, the action of $\bar a$ is adjoint to that of $a$, and the Riemann form $E$ takes integer values on pairs of lattice vectors. The normalization parameter satisfies $\bar\beta=1-\beta$. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FHermitianAction.lean&view=source&end=26#L20)

### L31 Typeclass instance L31

If $\bar a=0$, conjugating again gives $a=0$. Hence $a\ne0$ implies $\bar a\ne0$. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FHermitianAction.lean&view=source#L31)

### L34 action_comm

Since $rs=sr$ in the commutative ring, applying the ring homomorphism $F$ gives equality of the two compositions of endomorphisms. Evaluate at $x$ to obtain the commutation of the two actions. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FHermitianAction.lean&view=source#L34)

### L37 action_injective

Let $a\ne0$. Since the domain $R$ is a finite $\mathbb Z$-module, the algebraicity lemma `exists_smul_eq_mul` gives $b\in R$ and a nonzero integer $k$ with $ab=k\cdot1$. If $F(a)x=F(a)y$, apply $F(b)$. Preservation of multiplication and integer scalars by $F$ gives $kx=ky$. Since $k$ is nonzero over the complex numbers, $x=y$. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FHermitianAction.lean&view=source&end=38#L37)

### L41 action_isInvertible

By L37, $F(a)$ is injective. In finite complex dimension an injective endomorphism is onto, giving the linear equivalence constructed by `ofInjectiveEndo`. In finite dimension the resulting equivalence is continuous in both directions, giving an inverse in the algebra of continuous linear endomorphisms. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FHermitianAction.lean&view=source&end=42#L41)

### L48 IsHermitianAction.multiplier

The function `canonicalMultiplier` sends $x$ to $\exp(\pi i\,E(F(\beta)x,x))$. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FHermitianAction.lean&view=source#L48)

### L52 IsHermitianAction.normShift

Apply the theta-twisted translation for $B$ and divide by the canonical multiplier at the translation parameter given by L48. The exponential is nonzero, so the normalization is defined for every parameter. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FHermitianAction.lean&view=source#L52)

### L56 IsHermitianAction.divLattice

Take the inverse image of the additive group $L$ under $F(a)$. Its members are precisely those $y$ with $F(a)y\in L$. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FHermitianAction.lean&view=source#L56)

### L59 IsHermitianAction.MulKernel

Since $F(a)$ preserves $L$, we have $L\subseteq F(a)^{-1}(L)$. A coset is killed by the induced action precisely when its representative maps into the lattice. The kernel of multiplication by $a$ on $V/L$ is therefore $F(a)^{-1}(L)/L$. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FHermitianAction.lean&view=source#L59)

### L62 IsHermitianAction.map_divLattice_mem

Membership of $z$ in the inverse-image lattice gives $F(a)z\in L$ directly. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FHermitianAction.lean&view=source#L62)

### L65 IsHermitianAction.out_mem_iff_eq_zero

The chosen representative $z.\mathrm{out}$ has class $z$. Its class is zero exactly when it belongs to the subgroup $L$ used for the quotient, by `eq_zero_iff`. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FHermitianAction.lean&view=source&end=66#L65)

### L74 IsHermitianAction.riemannForm_beta

Adjointness gives $B(F(\beta)u,w)=B(u,F(\bar\beta)w)$. Substitute $\bar\beta=1-\beta$ and take the imaginary part with the normalization of the Riemann form to get $E(F(\beta)u,w)=E(u,w)-E(u,F(\beta)w)$. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FHermitianAction.lean&view=source&end=75#L74)

### L77 IsHermitianAction.isAppellHumbert

Conjugate symmetry makes the real part of $B$ symmetric, and L74 gives the adjoint identity for the Riemann form. Since $F(\beta)$ preserves the lattice, $E(F(\beta)l,m)$ is integral for lattice vectors $l,m$. Apply the canonical multiplier lemma to obtain the Appell–Humbert conditions. [Appell–Humbert conditions for the canonical multiplier](/proof/notes?file=src%2FLib%2FShimura%2FComplexTheta%2FCanonicalMultiplier.lean#l45-isappellhumbert_canonicalmultiplier) · [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FHermitianAction.lean&view=source&end=78#L77)

### L80 IsHermitianAction.riemannPhase_eq_one

Adjointness gives $E(F(a)x,y)=E(x,F(\bar a)y)$. The second argument on the right lies in $L$ by hypothesis, and $x$ lies in the dual lattice, so this value is an integer. Hence the phase $\exp(2\pi i E(F(a)x,y))$ equals $1$. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FHermitianAction.lean&view=source&end=82#L80)

### L84 IsHermitianAction.multiplier_eq_exp

The identity `IsAppellHumbert.sub_eq_riemannForm` rewrites the exponent $\pi iE(F(\beta)x,x)$ as
$\bigl(B(F(\beta)x,x)-B(x,F(\beta)x)\bigr)/2$.
By adjointness the first term is $B(x,F(\bar\beta)x)$, and $F(\beta)+F(\bar\beta)=1$. Hence the exponent is $B(x,F(\bar\beta)x)-B(x,x)/2$. Exponentiating gives the formula. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FHermitianAction.lean&view=source&end=85#L84)

### L87 IsHermitianAction.nsmul

Since $m>0$, multiplication by $m$ preserves conjugate symmetry and positive definiteness of $B$, as well as the adjoint identity. The Riemann form is multiplied by $m$, so its lattice values are still integral. Lattice preservation and $\bar\beta=1-\beta$ supply the remaining conditions. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FHermitianAction.lean&view=source&end=88#L87)

### L94 IsHermitianAction.card_mulKernel

Assume $a\ne0$ and that $L$ is a full-rank lattice. The operator $F(a)$ preserves $L$ and is injective by L37. The lattice index formula gives $[F(a)^{-1}L:L]=\det F(a)\,\overline{\det F(a)}$, the cardinality of the quotient in L59. [Index formula for the inverse image of a full-rank lattice](/proof/notes?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean#l107-relindex_comap_lattice) · [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FHermitianAction.lean&view=source&end=95#L94)

### L97 IsHermitianAction.Typeclass instance L97

Injectivity from L37 makes the determinant of the endomorphism nonzero, so its product with its conjugate in L94 is nonzero. The quotient therefore has nonzero index and is finite, giving the instance by `AddSubgroup.fintypeOfIndexNeZero`. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FHermitianAction.lean&view=source&end=99#L97)

### L104 IsHermitianAction.normShift_sum_eq_char_smul

Write $N_z$ for normalized translation and let $\xi$ be an additive character on the multiplication kernel. Assume $N_{F(a)l}f=f$ for every $l\in L$, and set $s=\sum_k\xi(-k)N_{F(a)k.\mathrm{out}}f$. For $z,z'\in L$, the composition law and L80 give $N_zN_{z'}=N_{z+z'}$. The phase is one because $L$ lies in the dual lattice and $F(\bar\beta)$ preserves $L$. Thus replacing $v\in F(a)^{-1}L$ by $v+l$ leaves $N_{F(a)v}f$ unchanged. [Composition law for normalized translations](/proof/notes?file=src%2FLib%2FShimura%2FComplexTheta%2FCanonicalMultiplier.lean#l54-isappellhumbertnormalizedshift_normalizedshift)

Apply $N_{F(a)y}$ to the sum. Both translation parameters in each term lie in $L$, so their composition gives $N_{F(a)(y+k.\mathrm{out})}$. Reindex by $k'=[y]+k$. Independence of the representative lets us use $k'.\mathrm{out}$ in the translated term. The character identity is $\xi(-k)=\xi([y])\xi(-k')$. Factor out $\xi([y])$ to recover $s$ as the remaining sum. [Lean source](/?file=src%2FLib%2FShimura%2FGoodReduction%2FHermitianAction.lean&view=source&end=111#L104)
