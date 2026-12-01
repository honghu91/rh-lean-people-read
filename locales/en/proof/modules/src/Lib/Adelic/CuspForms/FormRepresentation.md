# Unitary structure and finite-dimensional level spaces of definite unitary forms

Let $V$ be a unitary space that is positive definite at every infinite place, and let $\kappa$ be the given weight. Write $\Gamma$ for the image of the rational unitary group in the finite adelic group $G_f$, and $K_0$ for the standard compact open subgroup.

### L17 Space.exists_isUnitary_formTranslation

Let $B_0$ be the positive definite Weyl Gram pairing on the weight space. The compact unitary action at infinity preserves $B_0$, and therefore so does the weight action of the rational points. Define the pairing on forms by

$$
B(\phi,\psi)=\int_{\Gamma\backslash G_f} B_0(\phi(g),\psi(g))\,dg ,
$$

using the class integral normalized at $K_0$. The pointwise pairing is left $\Gamma$-invariant and fixed on the right by the intersection of the stabilizers of the two forms, so the class integral is defined. Its right-translation invariance gives $B(R(a)\phi,R(a)\psi)=B(\phi,\psi)$. [Invariance of the Weyl Gram pairing](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean#l111-gramform_conjweylrep) · [Pairing of forms and right translation](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FSmoothFormPairing.lean#l47-pairing_mem_smoothinvariants "Starts at the first subsection for these definitions or lemmas")

If $\phi\ne0$, then $B_0(\phi(g),\phi(g))\ge0$ for every $g$, with strict positivity at some $g$. Choose an open subgroup $J$ of $K_0$ fixing this pointwise function on the right, for instance the intersection of its right stabilizer with $K_0$. The class integral is the level-$J$ class sum times the positive factor $[K_0:J]^{-1}$. The representative of the double coset of this $g$ gives the same positive value, so the weighted class sum is strictly positive. Thus $B$ is positive definite and right translation is unitary. [The class integral as a class sum at a fixed level](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l158-classintegral_eq_of_le) · [Strict positivity of the class sum](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l138-classsum_pos)

[Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FFormRepresentation.lean&view=source&end=24#L17)

### L29 Space.finite_formTranslation_levelSpace

Let $K\le G_f$ be open and $\chi$ a complex character of $K$. Put $J=K\cap K_0$. Then $J$ is an open subgroup of $K_0$, and the finite-type condition passes from $K_0$ to $J$. Every form transforming by $\chi$ under $K$ transforms by $\chi|_J$ under $J$, so the original level space is a subspace of the corresponding space at level $J$. Values on the finitely many double coset representatives determine a form at level $J$. The level space thus embeds linearly into a finite product of copies of the weight space and is finite dimensional. Its subspace is also finite dimensional. [The finite-type property passes to open subgroups](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l99-hasfinitetypeof_le) · [Finite-dimensionality of the finite-type level space](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean#l131-finite_levelspace_smoothformrep)

[Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FFormRepresentation.lean&view=source&end=32#L29)
