# Tate strings of roots in normalized Hecke polynomials

### L15 exists_integral_multiple_eval_one

Suppose $B$ is monic, all coefficients of $C$ belong to the valuation ring, and $AB$ and $A'B$ are each congruent to $C$ coefficientwise modulo the maximal ideal. Write $\|F\|_{\rm coeff}=\max_i|[X^i]F|_\ell$ for the coefficient norm. The ultrametric triangle inequality gives

$$
\|(A-A')B\|_{\rm coeff}<1,\qquad \|AB\|_{\rm coeff}\le1.
$$

The monic division bound $\|F\|_{\rm coeff}\le\|FB\|_{\rm coeff}$ gives $\|A-A'\|_{\rm coeff}<1$ and $\|A\|_{\rm coeff}\le1$. Evaluating at $X=1$ gives $|A(1)-A'(1)|_\ell<1$. Since $|A'(1)|_\ell\ge1$, the ultrametric inequality gives $|A(1)|_\ell=1$. Thus $e=A/A(1)$ is integral and satisfies $A\mid e$ and $e(1)=1$. [Coefficient bound for division by a monic polynomial](/proof/notes?file=src%2FLib%2FGaloisRep%2FWeightCongruence%2FWeightCongruence.lean#l168-norm_coeff_le_of_mul_monic "Starts at the first subsection for these definitions or lemmas") · [Lean source · Construct $e$](/?file=src%2FNew%2FSelmer%2FHeckeString.lean&view=source&end=26#L13)

### L30 exists_eventually_no_eigenvalue_one

Suppose $T$ is continuous, $T(\delta_i)=y^i A$, and $|y^j-1|_\ell=1$ for $1\le j\le4n+2$, where $n$ is the matrix size. The condition $|\det(1-T)|_\ell\ge1$ defines an open set because the determinant is continuous and $\{x:|x|_\ell<1\}$ is closed in the nonarchimedean field. If no $\delta_i$ has a neighborhood satisfying the condition, then at each $\delta_i$ one has $|\det(1-T(\delta_i))|_\ell<1$. [Lean source · Reduce the neighborhood condition to pointwise values](/?file=src%2FNew%2FSelmer%2FHeckeString.lean&view=source&end=37#L28)

Take $i=0,\ldots,n$. Factoring $\det(1-y^i A)$ into eigenvalue factors shows that for each $i$ some eigenvalue $\lambda_i$ of $A$ satisfies $|1-y^i\lambda_i|_\ell<1$. If $i<j$ and $\lambda_i=\lambda_j$, the difference of the two quantities within distance less than one of $1$ has norm less than $1$, whereas

$$
|y^j\lambda_i-y^i\lambda_i|_\ell
=|y^i\lambda_i|_\ell\,|y^{j-i}-1|_\ell=1.
$$

Thus $\lambda_0,\ldots,\lambda_n$ are distinct. This contradicts the characteristic polynomial's degree $n$, proving the required neighborhood exists. [Lean source · Contradiction from the number of roots](/?file=src%2FNew%2FSelmer%2FHeckeString.lean&view=source&end=42#L35)

[Lean source](/?file=src%2FNew%2FSelmer%2FHeckeString.lean&view=source&end=42#L30)

### L52 isRoot_hecke_string

Suppose the eigenform's normalized representation $N(g)=\chi(g)R(g)$ has eigenvalue $1$ for every $g$. At a split place $w$ away from $\ell$, write $q$ for the place norm and $\phi$ for geometric Frobenius. Spherical local-global compatibility gives $\iota_\ell(S)(R(\phi))=0$. The normalization satisfies $\chi(\phi)=\iota_\ell(\nu)^{-1}$, where $\nu$ is the automorphic Frobenius scalar. Thus eigenvalue $1$ of $N(\phi)$ corresponds to eigenvalue $\iota_\ell(\nu)$ of $R(\phi)$, giving $S(\nu)=0$. [Spherical local-global compatibility](/proof/notes?file=src%2FLib%2FGaloisRep%2FMain%2FSphericalAllRanks.lean#l16-sphericalcompat_std) · [Lean source · Transfer eigenvalue $1$ to the Hecke polynomial](/?file=src%2FNew%2FSelmer%2FHeckeString.lean&view=source&end=62#L49) · [Frobenius value of the normalizing character](/proof/notes?file=src%2FNew%2FSelmer%2FAptTupleDefs.lean#l73-chioneinv_spec)

The unitary local representation has a nonzero spherical eigenvector, so the root string lemma applies. Put $t=\#n-\#r$. The automorphic scalar satisfies $|\nu|^2 q^t=q^{\#n}$ for the complex absolute value. The lemma now gives the roots $\nu,\nu q,\ldots,\nu q^{t-1}$ of $S$. [Root string lemma for a unitary spherical representation](/proof/notes?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean#l166-isroot_string_of_norm)

### L68 eventually_heckePoly_eq_string_mul

On the Frobenius filter restrict to places satisfying the local-global coefficient estimate that are split and away from $\ell$. Write $\phi$ for geometric Frobenius and take $d=\iota_\ell^{-1}(\chi(\phi))^{-1}$. The root string lemma gives the roots $q^i$ of $H(dX)$ for $0\le i<t$. Since $q>1$, the linear factors are pairwise coprime, giving

$$
H(dX)=\left(\prod_{0\le i<t}(X-q^i)\right)T(X).
$$

Over the $\ell$-adic field set $B=\prod_{0\le i<t}(X-\operatorname{cyc}(\phi)^{-i})$, $A=\chi(\phi)^{\#n}\iota_\ell(T)$, and $C=\operatorname{charpoly}N(\phi)$. Local-global compatibility bounds the difference between the Hecke and Galois characteristic-polynomial coefficients by $1/2$. Rescaling the Hecke variable and leading coefficient gives $AB$. Since $\chi(\phi)$ has norm one, the scaled coefficient difference is still less than $1$. By hypothesis $C$ is integral and $A'B$ is coefficientwise congruent to $C$ modulo the maximal ideal, with $|A'(1)|_\ell\ge1$. Apply the monic-factor result to these four polynomials to find integral $e$ with $A\mid e$ and $e(1)=1$. The scalar $\chi(\phi)^{\#n}$ is invertible, so $\iota_\ell(T)\mid e$. [Lean source · Factor out the root string](/?file=src%2FNew%2FSelmer%2FHeckeString.lean&view=source&end=81#L64) · [Lean source · Check the congruence after rescaling](/?file=src%2FNew%2FSelmer%2FHeckeString.lean&view=source&end=87#L82) · [Construction of the integral polynomial $e$](#l15-exists_integral_multiple_eval_one)

[Lean source](/?file=src%2FNew%2FSelmer%2FHeckeString.lean&view=source&end=87#L68)
