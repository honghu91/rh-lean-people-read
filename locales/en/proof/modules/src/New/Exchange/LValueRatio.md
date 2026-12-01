# Character pairs and powers of twists

## Finiteness of the set of character pairs

### L14 Data.finite_pair

The pair is determined by its archimedean weight $-c$, the integer $z$, the automorphic character $\nu$, and its tame part $\psi$. There are finitely many infinite places, and every weight coordinate is a natural number with $c_\tau\le\lfloor4b\rfloor$, so there are finitely many possible vectors $c$. The integer $z\in[1,t_D]$ also has finitely many possible values.

For each weight vector $c$ that occurs, choose a representative pair $(\nu_c,\psi_c,z_c)$. For any pair of the same weight, $\nu\nu_c^{-1}$ has archimedean weight zero and its tame part $\psi\psi_c^{-1}$ is still supported at the chosen places. The quotient with its tame data therefore belongs to the finite group of tame characters on that fixed support. The original pair can be recovered from $c,z$ and the quotient data by multiplying by the representative. This gives an injection into a product of three finite sets, proving finiteness. [Definition of a character pair](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l115-datapair) · [Finiteness of tame characters on a fixed support](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean#l107-autcharfinite_tamechars) · [Lean source · choosing a representative at each weight and embedding into a finite product](/?file=src%2FNew%2FExchange%2FLValueRatio.lean&view=source&end=18#L13)

## Powers and their defining conditions

### L22 Data.TameChar.pow

For a tame character $\vartheta$, take the power $\vartheta^n$ for a natural exponent, raise each local $\psi_w$ to the $n$th power, and retain the original set $Q$. Multiplying the archimedean weight by $n$ leaves it zero. Outside $Q$, the $n$th power of the local value $1$ remains $1$. The disjointness of $Q$ from its conjugate and the coprimality condition on the level norm depend only on $Q$. The original proofs establish them for the power as well. [Lean source · taking powers and retaining the support conditions](/?file=src%2FNew%2FExchange%2FLValueRatio.lean&view=source&end=23#L20)

### L27 Data.MFoldTwist

In addition to the conditions for a twist, require that every $1\le n\le m$ retain the ramification set $Q$. For each $w\in Q$, the local tame character $\psi_w^n$ must still be nontrivial. [Lean source · nontriviality of the listed powers at the ramified places](/?file=src%2FNew%2FExchange%2FLValueRatio.lean&view=source&end=28#L25)

### L32 Data.chainChar

For the $j$th lift use the automorphic character $\mu_j^0\vartheta^j$, where $\mu_j^0$ is the original lifting character for this step. [Lean source · obtaining the character for each step from the corresponding power](/?file=src%2FNew%2FExchange%2FLValueRatio.lean&view=source&end=32#L30)

### L34 Data.instOneTws

The support $Q$ of the trivial twist is empty. For every $1\le n\le m$ the local nontriviality requirement holds vacuously. The trivial twist with this proof is the distinguished element of the type of $m$-fold twists. [Lean source · the trivial twist and the empty support](/?file=src%2FNew%2FExchange%2FLValueRatio.lean&view=source#L34)

### L36 Data.instCoeTwsTwist

An $m$-fold twist consists of its underlying twist and a condition on its powers. The coercion to ordinary twists selects that underlying twist. [Lean source · projecting to the underlying twist](/?file=src%2FNew%2FExchange%2FLValueRatio.lean&view=source#L36)

### L39 Data.MFoldTwist.powTwist

For $n\in[1,m]$, take $\vartheta^n$ as a tame character. The defining condition of the $m$-fold twist gives $\psi_w^n\ne1$ for every $w\in Q$. This proves the pointwise nontriviality required to make the power into an ordinary twist. [Lean source · applying the `pow_ne_one` field](/?file=src%2FNew%2FExchange%2FLValueRatio.lean&view=source&end=40#L38)

### L42 Data.twist_one_spec

By definition the trivial twist has automorphic character $1$ and support $\varnothing$. The distinguished $m$-fold twist has this twist as its underlying twist. Expanding these definitions gives the three equalities. [Lean source · expanding the trivial twist and the underlying twist](/?file=src%2FNew%2FExchange%2FLValueRatio.lean&view=source&end=43#L42)

### L47 Data.Pair.ratio

For the sign $s=\pm1$, the twisted ratio is $|L^{S\cup Q}(z,(\nu\vartheta^s)^{-1})|/|L^S(z,\nu^{-1})|$, with $S$ the set of chosen places. Both values omit the Euler factors at $S$ and its conjugates. The numerator also omits the factors at $Q$ and its conjugates. The real ratio is regarded as a complex number. [Nonvanishing and reality of the twisted ratio](/proof/notes?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean#l125-datapairratio_ne_zero_and_real) · [Lean source · definition of the twisted ratio](/?file=src%2FNew%2FExchange%2FLValueRatio.lean&view=source&end=48#L45) · [The omitted Euler factors](/proof/notes?file=src%2FLib%2FClassField%2FHeckeL%2FAutCharLFunction.lean#l51-autcharl)
