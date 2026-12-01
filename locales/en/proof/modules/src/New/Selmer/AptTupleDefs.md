# Rows, columns, and apt labels in Selmer denominator bounds

Rows and columns here are Galois representations. Write $G_E$ for the absolute Galois group of $E$, $g^c$ for the conjugation action, and $\chi_\ell$ for the cyclotomic character. [Absolute Galois group and place notation](/proof/notes?file=src%2FNew%2FSelmer%2FLevelPlacesChosen.lean)

### L21 IsConjSelfDual

Require $R$ to be continuous and its trace pairing to be nondegenerate. For each $g$, require $\operatorname{tr}R(g^c)=\chi_\ell(g)^{-(t-1)}\operatorname{tr}R(g^{-1})$. Here $t-1$ is a truncated natural-number difference, so the exponent is zero when $t=0$. [Lean source · The three conjugate self-duality conditions](/?file=src%2FNew%2FSelmer%2FAptTupleDefs.lean&view=source&end=24#L19)

### L27 crudeUnit

Put $\operatorname{crudeUnit}(\ell,D)=v_\ell(M_k)+2^{-\ell}$, where $M_k=D.\mathrm{chosenGroupOrder}$. This single local quantity bounds differences of roots at the chosen places. Its final term is controlled by a geometric series when summing over primes. [Lean source · Definition of the local budget](/?file=src%2FNew%2FSelmer%2FAptTupleDefs.lean&view=source&end=27#L26)

### L34 SelmerLengthLe

This condition applies to every sufficiently large coefficient ring $O$. Choose a stable lattice $u$ in $R$, a realization of the character $\psi$ over $O$, and a representative of the scalar $z$ in $O$. The twisted lattice $\rho=\psi u$ satisfies $\rho(\gamma)=zI$, with $z-1$ a unit and $\chi_\ell(\gamma)=1$. Modulo $\ell^m$, allow ramification only above $\ell$, the designated primes, and $Q\cup\overline Q$. Impose the crystalline relations and require the cocycles to vanish at $\gamma$. The resulting module has normalized length at most $(10D.f\,\#n+1)\operatorname{crudeUnit}(\ell,D)$. [Lean source · Stable lattice, cocycles, and normalized length](/?file=src%2FNew%2FSelmer%2FAptTupleDefs.lean&view=source&end=38#L30)

### L43 IsColumn

A column is a conjugate self-dual representation with parameter $t$ and jump multiset $J$. At places outside the extra level $S$, as well as at places above $\ell$ or a designated prime, require finite local type and the prescribed jumps $J$. At any such place not above a designated prime, also require good local type. Finite type means finite inertia image away from $\ell$ and potential crystallinity at $\ell$. Good type means unramifiedness or crystallinity, respectively. [Lean source · Local conditions on a column](/?file=src%2FNew%2FSelmer%2FAptTupleDefs.lean&view=source&end=45#L40) · [Good local type, finite type, and prescribed jumps](/proof/notes?file=src%2FLib%2FGaloisRep%2FMain%2FLocalEmbedding.lean#l30-isgoodat "Starts at the first subsection for these definitions or lemmas")

### L50 IsRow

A row is a column with empty extra level whose jumps satisfy the row-type constraints. At each place above a designated prime other than $\ell$, choose an inertia element $\gamma$ and a local unit integer $N$ such that the $N$-th power of every inertia image is $1$. The determinant valuations after subtracting $1$ from the matrices of $\gamma$ and its conjugate inverse must both be at most $\#n\operatorname{crudeUnit}(\ell,D)$. At a chosen place, take the prescribed tame generator for $\gamma$. [Lean source · Inertia conditions on a row](/?file=src%2FNew%2FSelmer%2FAptTupleDefs.lean&view=source&end=54#L47)

Over each sufficiently large coefficient ring, the Galois matrices of every stable lattice must span the full matrix algebra. Also require a scalar action at an element of cyclotomic value $D.g_i^{\#n}$. An inertia element above a designated prime away from the coefficient prime must act by a scalar $y$ such that $|(y^{\ell^a})^j-1|_\ell=1$ for all $a\ge0$ and $1\le j\le4\#n+2$. [Lean source · The matrix span and the two scalar actions](/?file=src%2FNew%2FSelmer%2FAptTupleDefs.lean&view=source&end=59#L55)

[Lean source](/?file=src%2FNew%2FSelmer%2FAptTupleDefs.lean&view=source&end=59#L50)

### L68 chiOneInv

Invert the source character $O.a$ of the auxiliary pair $O$, algebraize it with parameters $(-\#r,0)$, and take the $\ell$-adic avatar. The resulting one-dimensional character $\chi$ normalizes the representation attached to a target form. [Lean source · The normalizing character](/?file=src%2FNew%2FSelmer%2FAptTupleDefs.lean&view=source&end=68#L66)

### L73 chiOneInv_spec

Let $A$ lie over $w\nmid\ell$, and suppose $s^{-1}$ acts on the residue field by the $q_w^k$-th power. Local Artin reciprocity supplies a local representative for $s$ whose valuation is determined by $k$. The normalizing character is unramified at $w$, so its value is the corresponding power of the uniformizer value. Substituting the algebraization parameters identifies that value with the embedded inverse of the automorphic scalar $\nu_w=O.a.\mathrm{frobValue}(r,w)$. Hence $\chi(s)=\iota_\ell(\nu_w)^{-k}$. [Lean source · Local Artin reciprocity and the automorphic scalar](/?file=src%2FNew%2FSelmer%2FAptTupleDefs.lean&view=source&end=79#L70)

### L82 normalisedRep

Scale each matrix by the preceding character, setting $N(g)=\chi(g)R(g)$. For each fixed group element $g$, its matrix eigenvalues are scaled by $\chi(g)$. [Lean source · Normalization by a character twist](/?file=src%2FNew%2FSelmer%2FAptTupleDefs.lean&view=source&end=82#L81)

### L86 twistedLabel

At the chosen place of index $i$, use the faithful residue-field character to name $\psi_w^{-1}$ by a residue-field unit. Multiply each root of $c_i$ by this unit, preserving multiplicity, to obtain the polynomial $\widetilde c_i$. [Lean source · Scaling the roots of the label](/?file=src%2FNew%2FSelmer%2FAptTupleDefs.lean&view=source&end=87#L84)

### L92 IsApt

Aptness imposes conditions on both the auxiliary pair and the labels. The pair uses the level of $\vartheta$ and tame character $\omega^j\vartheta$ for $1\le j\le D.m$. The source rank $\#r$ and the rank difference $t$ are odd and bounded by $D.r,D.t$ respectively. Each $c_i$ is a label of degree $\#r$, and its scaled label has no root $1$. Over each designated prime there must be a primitive label of degree $D.r=\#r$, or the label $X-1$ in rank one. [Lean source · Conditions for an apt tuple](/?file=src%2FNew%2FSelmer%2FAptTupleDefs.lean&view=source&end=100#L89)

### L104 tupleProj

Take the tensor product $e_c$ of the central idempotents for the individual labels. The action of the finite groups at the chosen places maps $e_c$ to a projection on the form space. [Lean source · The projection from the label tuple](/?file=src%2FNew%2FSelmer%2FAptTupleDefs.lean&view=source&end=104#L102)

### L108 HasRow

Require $R$ to be a row for some jump type. For any tame twist $\vartheta$, take an auxiliary pair $V$ whose character is the base pair's character times $\vartheta$. For every eigenform on $V$ lifting the specified source form, the normalized attached representation must have trace $\vartheta_\ell^{-1}(g)\operatorname{tr}R(g)+\sum_{0\le e<t}\chi_\ell(g)^{-e}$ at each $g$, where $t$ is the rank difference of $V$. [Lean source · One row for all tame twists](/?file=src%2FNew%2FSelmer%2FAptTupleDefs.lean&view=source&end=110#L106) · [Existence of a row for all twists](/proof/notes?file=src%2FNew%2FSelmer%2FRowsExist.lean#l29-exists_row_for_all_twists)

### L114 IsLabelledColumn

A labelled column adds a tame inertia condition to the column conditions. At a chosen place the tame exponent converts the label roots into $\ell$-adic scalars. The polynomial with these roots, with multiplicities retained, satisfies the local annihilation condition. The residue-field extension degree $(\#r)!$ is divisible by every $1\le d\le\#r$, so the extension contains the roots of each irreducible factor of degree at most $\#r$. [Lean source · The labelled column conditions](/?file=src%2FNew%2FSelmer%2FAptTupleDefs.lean&view=source&end=116#L112) · [Tame exponents and the label condition](/proof/notes?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FTameExponent.lean#l30-islabelledat)
