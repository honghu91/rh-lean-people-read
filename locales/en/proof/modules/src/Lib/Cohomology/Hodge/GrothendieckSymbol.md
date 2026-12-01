# Grothendieck symbols, their transformation law, and the product formula

### L22 jouanolouRel

Take pairs $(v,\ell)$ satisfying $\ell\cdot\overline{f(v)}=1$. Under a test morphism both factors vary naturally and the base ring map preserves finite sums, products and $1$. Thus the relation is preserved. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FGrothendieckSymbol.lean&view=source&end=24#L22)

### L26 exists_jouanolouRel_of_unimodular

Project a tuple generating the unit ideal to the base ring, where it still generates the unit ideal. By mem_span_range_iff_exists_fun, express $1$ as a linear combination of its coordinates and take the coefficient vector as $\ell$. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FGrothendieckSymbol.lean&view=source&end=28#L26)

### L32 Typeclass instance L32

The Hodge coefficient at this test is the underlying additive group of the exterior algebra, with its original $c.\mathrm{baseAlg}$-module structure. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FGrothendieckSymbol.lean&view=source#L32)

### L36 detCochain

Send the free generator with $d$ witnesses to $\det(\ell_i)\,\omega(v)$ and extend to the free abelian group. The determinant commutes with the base ring map along a test morphism, $\omega$ is natural, and the exterior algebra map preserves the corresponding scalar action. This gives a natural transformation. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FGrothendieckSymbol.lean&view=source&end=38#L36)

### L40 sum_minor_eq_mul_det

Since every row has dot product $1$ with $f$, replace column $i$ by a column of $1$s. Laplace expansion along column $i$ gives the sum of cofactors on the left. The column of $1$s is also the linear combination of the original columns with coefficients from $f$. Every term except the one for column $i$ has a repeated column and vanishes. Thus det_updateCol_sum gives determinant $f_i\det t$. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FGrothendieckSymbol.lean&view=source&end=43#L40)

### L47 detCocycle

On a generator with $d+1$ witnesses the boundary deletes one witness at a time with alternating signs. Pad the matrix of $d+1$ rows by a zero first column, and pad the coordinate vector with a leading $0$, which preserves all witness relations. Apply sum_minor_eq_mul_det at the first column to get zero for the alternating minor sum. Multiplying by $\omega(v)$ yields the value of detCochain on the boundary, namely $0$. Hence detCochain descends through the cokernel to detCocycle. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FGrothendieckSymbol.lean&view=source&end=50#L47)

### L52 pi_comp_detCocycle

The cokernel universal property defines detCocycle, whose composite with the quotient map is detCochain by definition. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FGrothendieckSymbol.lean&view=source#L52)

### L56 volumeForm

For a point $v=(a_i,m_i)_i$, send the free generator to $m_1\wedge\cdots\wedge m_d$. The lemma exteriorMap_iotaMulti gives naturality because the exterior algebra map applies to each wedge factor. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FGrothendieckSymbol.lean&view=source&end=57#L56)

### L61 symbolClass

Each point of the unimodular open subfunctor has a witness by exists_jouanolouRel_of_unimodular. Use detCocycle with volumeForm, then use cocycleClass to take the relative class of degree $d$. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FGrothendieckSymbol.lean&view=source&end=62#L61)

### L68 IsInducedByCoords

For each test $C$ and morphism $\sigma:c\to C$, require the generator $[\sigma]$ of the relative free group to map to the relative generator with coordinates obtained by applying $\sigma$ to $f$ entrywise. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FGrothendieckSymbol.lean&view=source&end=75#L68)

### L79 symbolClass_transformation

Suppose $\alpha,\beta$ are induced by coordinate tuples $f,g$ in the square-zero extension. Write $f=(v,\omega)$ and $g=(\bar g,\eta)$. Assume $v=M\bar g$ and set $I=(v_1,\ldots,v_d)$. Modulo $I$ assume $h_N:\omega\equiv N\eta$ and $h_a:\det N\equiv a\det M$, with $a\in k$. Let $U$ be the open subfunctor where at least one $v_i$ becomes a unit. On $U$ the inverse of that unit gives a linear witness for $v$. For an exterior form $x$ of degree $d$, let $S(x)$ be the relative class of the cocycle $(\sigma,\ell_1,\ldots,\ell_d)\mapsto\det(\ell_j)\,\sigma(x)$, where the $\ell_j$ are witnesses for $v$. The construction uses homReprEquiv, detCocycle and cocycleClass. Precomposing with the cokernel projection makes additivity visible on each generator of detCochain, so the class is additive in the form of degree $d$.

If $v=M\bar g$, multiplying each witness row $\ell$ by $\sigma(M)$ gives a witness for $\sigma(\bar g)$. Matrix multiplication commutes with test maps, so this change of witnesses is natural. Use pull_cocycleClass to compare the cocycles on the two witness systems. Since $\det(\ell\,\sigma(M))=\det(\ell)\,\sigma(\det M)$ and the exterior form is mapped factorwise, we obtain $a\,\beta^*[\mathrm dT/T]=S((a\det M)\,\eta_1\wedge\cdots\wedge\eta_d)$. For $\alpha$ use the same formula with $M$ the identity matrix and $a=1$. This gives $\alpha^*[\mathrm dT/T]=S(\omega_1\wedge\cdots\wedge\omega_d)$.

First show that $S$ kills any wedge of $d$ vectors $m_j$ multiplied by a coefficient $rv_i$. Take a new coordinate tuple $g'$ whose base part is standard basis vector $i$ and whose module entries are $m_j$, with entry $i$ replaced by $rm_i$. Replacing column $i$ of the identity matrix by $v$ gives a matrix sending $\overline{g'}$ to $v$ and having determinant $v_i$. Since $g'$ maps to a unimodular tuple at every test, the induced relative map is zero. The witness transformation formula yields $S(rv_i\,m_1\wedge\cdots\wedge m_d)=0$. Additivity extends this to coefficients in $I$.

Expand the difference of the two numerators in the standard basis of the exterior power. Each coefficient is the difference of corresponding minors with their indicated scalars. In $A/I$, assumption $h_N$ makes each minor matrix for $\omega$ equal to $N$ times that for $\eta$. Multiplicativity of the determinant and $h_a$ identify its determinant with $a\det M$ times the minor for $\eta$. Thus every difference coefficient lies in $I$, and the preceding step shows the entire difference maps to zero under $S$. [Pull back the cocycle class along a map of witnesses](/proof/notes?file=src%2FLib%2FCohomology%2FHodge%2FWitnessCocycles.lean#l181-witnessedpull_cocycleclass) · [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FGrothendieckSymbol.lean&view=source&end=108#L79)

### L112 symbolClass_one

Use exists_map_extClass_comp to transfer the degree-one relative class given by the short exact witness boundary sequence and detCocycle to the short exact sequence of the free group on the open part. This gives a coefficient map $\omega$, and the relative class is the extension class followed by the degree-zero class of $\omega$. Concretely, for a unimodular point $v=a+m$ choose the one-dimensional witness $\ell$ with $\ell a=1$. The boundary of the generator with this witness is the open generator of $v$, and the determinant cocycle value is $\ell\,\iota(m)=\iota(\ell m)$. By the pointwise formula for the coefficient map, $\omega(v)$ is this value. Take $w=\ell m$, so $aw=m$. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FGrothendieckSymbol.lean&view=source&end=120#L112)

### L123 affineSpace.snoc

Append the unique coordinate of the one-dimensional point to the original $d$-tuple. Test morphisms act entrywise and commute with appending by comp_snoc. [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FGrothendieckSymbol.lean&view=source&end=128#L123)

### L132 symbolClass_succ

Assume the base field has characteristic zero. Let $G$ be the one-dimensional unimodular open and $x=a+m$ the last coordinate. Appending the coordinate respects the specified opens because the ideal generated by the enlarged tuple contains that of the original tuple or of the last coordinate whenever either is the unit ideal. For $(v,x)$ use witness rows $\ell$ that pair to $1$ with the enlarged base tuple and have final entry $0$ if $x\notin G$. If $v$ is unimodular, append zero to its witness. If $x$ is unimodular, the enlarged tuple is unimodular and has a witness directly. This restriction is preserved by test morphisms.

On witness chains, send $(v,x)$ with its witnesses to the chain of witnesses for $v$ obtained by dropping the final entry of each row, tensored with $[x]\in\mathbf Z[\mathbb A^1]/\mathbf Z[G]$. When $x\in G$ the generator is zero, so set the map to zero there. This map is natural and commutes with reindexing witnesses. If the image of the last coordinate is in the open part the tensor vanishes. Otherwise, both composites delete the last entry of each witness. At the stage without any witnesses the map is the relative product map. By map_cocycleClass, right tensoring the degree $d$ symbol by $\mathbf Z[\mathbb A^1]/\mathbf Z[G]$, pulling back and multiplying by $(-1)^d$ are represented by a cocycle $y$ on the restricted witnesses.

By symbolClass_one the one-dimensional symbol is the extension class for $G$ followed by the coefficient map $\omega$ for $dT/T$. In the cup product, moving this extension class past the symbol of degree $d$ introduces $(-1)^d$ by extClass_sign_comm. The original cup product is therefore the class of $y$ followed by the tensored extension class for $G$ and pushed forward along $1\otimes\omega$ and exterior multiplication. The same calculation on homogeneous classes uses TotalH.cup_of, target naturality of the cup product, and Yoneda associativity.

Lift $y$ to a cochain with $\mathbf Z[\mathbb A^1]$ as its second factor before taking the relative quotient. On $d$ witnesses the lift is $(-1)^d\det(\mathrm{init}\,\ell_j)$ times the volume form of $v$, tensored with the free generator for $x$. Projection recovers $y$. By exists_map_extClass_comp, composition with the extension is represented by a cocycle of degree $d+1$ that can be computed from the lifted cochain on boundaries. For a matrix $L$ of $d+1$ witness rows, apply sum_minor_eq_mul_det at the last column. The minor sum with the boundary signs and $(-1)^d$ is $a\det L$. If $x\in G$, lift this boundary value to the generator of the open part and apply $\omega$ to give $\iota(w)$ with $aw=m$. Multiplying by the volume form of $v$ yields $\det L$ times the volume form of the enlarged tuple. If $x\notin G$, the entire final witness column is zero and $\det L=0$. The zero lift of the boundary value gives the same formula. Via pull_cocycleClass the restricted witnesses serve as witnesses for the enlarged tuple, so this cocycle is the pullback of the determinant symbol of degree $d+1$ along the map appending the last coordinate. [Map the cocycle class on witnesses](/proof/notes?file=src%2FLib%2FCohomology%2FHodge%2FWitnessCocycles.lean#l166-witnessedmap_cocycleclass) · [Sign for commuting with an extension class](/proof/notes?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean#l22-totalhextclass_sign_comm) · [Compute composition with an extension by a boundary lift](/proof/notes?file=src%2FLib%2FCohomology%2FHodge%2FWitnessCocycles.lean#l157-witnessedexists_map_extclass_comp) · [Lean source](/?file=src%2FLib%2FCohomology%2FHodge%2FGrothendieckSymbol.lean&view=source&end=177#L132)
