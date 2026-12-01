# Factoring through closed immersions, descent of relations, and constant functions

### L15 le_ker_iff_factors

If $I\subseteq\ker\gamma$, the quotient universal property gives $S/I\to B$, and taking spectra gives the factorization. Conversely, a factorization expresses $\gamma$ as the quotient map followed by the ring map induced by the factoring arrow. The ideal $I$ maps to zero in the quotient and hence under $\gamma$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FConstantFunctions.lean&view=source&end=17#L15)

### L22 exists_ideal_le_ker_iff_factors

Pull back the closed immersion $i$ along $a:\operatorname{Spec}S\to X$. The result is again a closed immersion, so it is of the form $\operatorname{Spec}(S/I)\to\operatorname{Spec}S$. If $i$ is locally of finite presentation, the pullback has that property too. The quotient map is then a surjective finitely presented ring map, so its kernel $I$ is finitely generated. For any $\gamma:S\to B$, the pullback universal property identifies factorization through $i$ with factorization through this closed subscheme. L15 identifies the latter condition with $I\subseteq\ker\gamma$. [The kernel criterion for factorization through a closed subscheme](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FConstantFunctions.lean#l15-le_ker_iff_factors) · [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FConstantFunctions.lean&view=source&end=29#L22)

### L36 exists_hom_of_rel

On $A$ take the sieve $D$ of arrows $y:T\to A$ admitting a related $W$-point. It is a sieve because the relation is stable under pullback. It contains the given fpqc cover, so $D$ is covering for the canonical topology. From $R(x,y)$ and $R(x',y)$, subtraction gives $R(x-x',0)$. The kernel condition and additivity of $f$ give $f(x)=f(x')$. Thus on any arrow $y$ of $D$ one can prescribe $f(x)$ independently of the chosen witness. Pullback stability makes these values compatible on overlaps. Gluing in the representable sheaf gives $F:A\to B$ with $F(y)=f(x)$ for each related pair.

To verify additivity, on $A\times_S A$ pull back $D$ along addition and along the second projection and intersect the two covering sieves. On a test object in that intersection choose $x,x'$ related to $y+y'$ and $y'$, respectively. Subtraction makes $x-x'$ related to $y$, so
$F(y+y')=f(x)=f(x-x')+f(x')=F(y)+F(y')$。
Separatedness of the representable sheaf extends the equality to all of $A\times_S A$, proving that $F$ is additive. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FConstantFunctions.lean&view=source&end=49#L36)

### L55 HasConstFunctions

Require each global regular function $c$ to take the same value on any two $B$-points whose compositions with $s$ agree. The values are obtained by the evaluation maps on global sections. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FConstantFunctions.lean&view=source&end=56#L55)

### L60 hasConstFunctions_of_isPullback

The abelian variety $A$ is integral and proper, so `isField_of_universallyClosed` makes $\Gamma(A,\mathcal O_A)$ a field. The zero section gives an injection from this field into $k$, left inverse to the structure map $k\to\Gamma(A,\mathcal O_A)$. Injectivity of that left inverse makes the structure map surjective. The base change map $k\to C$ is flat since $k$ is a field. By `isIso_pushoutSection_of_isQuasiSeparated_of_flat_right` and `isIso_pushoutSection_iff`, the affine base and quasi-compactness and quasi-separatedness of $A$ give a pushout on global sections. In it $\Gamma(A)$ and $C$ are pushed out over $k$ to $\Gamma(X)$. A surjective ring map is an epimorphism, and pushout preserves epimorphisms. Thus the arrow from $C$ to $\Gamma(X)$ is an epimorphism. Two points with the same image in the base give evaluations that agree on $C$. Cancel this epimorphism to make the evaluations equal on all global functions. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FConstantFunctions.lean&view=source&end=69#L60)
