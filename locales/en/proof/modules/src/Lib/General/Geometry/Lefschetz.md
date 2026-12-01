# Reduced closures, finite group covers, and Hecke local terms

### L23 ReducedClosure

The data consist of a closed subscheme $W$ of the product over $S$ of the schemes $Z_j$, and lifts of the given complex points to $W$. Composing each lift with the closed immersion gives the original tuple of coordinate points. The lifts must form a separating family, meaning they are dense in the reduced scheme. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FLefschetz.lean&view=source&end=29#L23)

### L35 Typeclass instance L35

The separating-family condition includes reducedness of the target. Projecting to this condition supplies the instance. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FLefschetz.lean&view=source#L35)

### L39 ReducedClosure.proj

Map $W$ into the fibre product by the closed immersion, then project to factor $j$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FLefschetz.lean&view=source#L39)

### L41 ReducedClosure.point_comp_proj

By point_incl the composite of $\operatorname{point}(a)$ with the inclusion is the product map of the $F_j(a)$. Apply the product projection identity. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FLefschetz.lean&view=source&end=42#L41)

### L44 Typeclass instance L44

Apply exists_reduced_closure to the complex points of the product. This gives a closed immersion, the point lifts, and separation. Composing the immersion with the product structure map gives the structure map to $S$. Compatibility with the lifts makes these data a ReducedClosure over $S$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FLefschetz.lean&view=source&end=45#L44)

### L47 ReducedClosure.hom_ext

Equality on every projection gives equality of the two composites into the product by Pi.hom_ext. The closed immersion is a monomorphism, so it cancels and gives $f=g$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FLefschetz.lean&view=source&end=48#L47)

### L50 ReducedClosure.exists_lift

First use the $f_j$ to map $C'.W$ to the product. By hypothesis the image of each dense complex point lies in the closed image of $C.W$, so exists_lift_of_dense_preimage lifts the map to $C.W$. The lifting identity gives compatibility with the structure map and every projection. At each complex point compare the projections and apply L47 to get compatibility with the point lifts. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FLefschetz.lean&view=source&end=55#L50)

### L66 etale_of_simply_transitive

Let $t:B\to A$ be the trace obtained by summing over the action. The sum is fixed by $G$ and lies in $A$. Injectivity of $A\to B$ gives a unique preimage defining a linear map. For each $g$ take the kernel of $B\otimes_A B\to B$ given by $b\otimes c\mapsto g(b)c$. These kernels are pairwise comaximal. A maximal ideal containing two of them would give two maps $B\to k$ in its residue field and two distinct group elements sending the first map to the second, contrary to uniqueness. The Chinese remainder theorem gives $u=\sum_i y_i\otimes x_i$ with image $1$ for the identity group element and zero otherwise. Hence $\sum_i t(zy_i)x_i=z$, a splitting through a finite free module. Thus $B$ is finite projective and flat. Applying the identity to $sy_i$ gives $\sum_i x_i\otimes sy_i=\sum_{i,j}t(sy_i y_j)x_i\otimes x_j$. The right side is symmetric in the tensor factors. Taking $s=1$ shows that $u$ is itself symmetric, so $(s\otimes1)u=(1\otimes s)u$. Multiplication takes $u$ to $1$. The tensor-product criterion gives formal unramifiedness, which together with flatness and finite projectivity gives étaleness. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FLefschetz.lean&view=source&end=84#L66)

### L90 isGaloisCovering_of_complex_points

The pair of points over a field of characteristic zero in the same fibre factors through $W\times_Z W$. Choose a countable residue-field point through which the pair factors, then embed this field into $\mathbb C$ extending the given map $R\to\mathbb C$. This uses injectivity of the maps from $R$ to both fields. For the complex points there is a unique group element taking the first to the second. The field embedding induces an epimorphism of spectra, so the equality and uniqueness descend to the countable field and then apply to the original field. The two other covering conditions are the assumed invariance and surjectivity. [Point over a countable residue field](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FSeparatingPoints.lean#l21-exists_countable_residue_point) · [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FLefschetz.lean&view=source&end=102#L90)

### L107 IsGaloisCovering.smoothOfRelativeDimension_baseChange

Since $R\hookrightarrow k$, the desired base change factors through the fraction field of $R$. Work on the generic fibre, then use stability of smoothness of a fixed relative dimension under base change. The covering condition and the residue field of a point in the fibre product show that any two scheme points in one fibre are in the same group orbit. The fibres are finite. Properness gives a finite morphism. The local rings of the generic fibre are localizations of the original local rings, so reducedness of $W$ passes to the generic fibre. A smooth chart of $Z$ gives a coordinate ring $A$ étale over an integrally closed base ring $P$. The affine preimage has finite reduced ring $B$. The group action restricts to this preimage and remains simply transitive on points over fields of characteristic zero.

For L66 let $F=\operatorname{Frac}(P)$. The finite étale $F$-algebra $A\otimes_P F$ splits as the product of its residue fields. By surjectivity of the cover, take a point of $B$ over the algebraic closure of each field to form a map $\chi$ into their product. Its restriction to $A$ is injective because $A$ is flat and embeds in the generic fibre and the product of fields. If $b\in B$ is group-invariant, simple transitivity on field-valued points makes every component of $\chi(b)$ fixed by the corresponding Galois group. Hence it comes from $A\otimes_P F$. It is integral over $A$, and integral closedness of the smooth chart in this generic algebra makes it the image of some $a\in A$. For any prime ideal of $B$, lying over for the integral extension gives a prime containing $\ker\chi$ with the same contraction to $A$. The fibre orbit property and invariance of $b$ put $b-a$ in the original prime. Thus $b-a$ is nilpotent, and reducedness gives $b=a$. By L66, $B/A$ is étale. Composing these charts of relative dimension zero with the charts of $Z$ of relative dimension $d$ makes the generic fibre of $W$ smooth of relative dimension $d$. [Étaleness from simple transitivity](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FLefschetz.lean#l66-etale_of_simply_transitive) · [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FLefschetz.lean&view=source&end=166#L107)

### L174 IsNullHecke

When $b$ satisfies regularity, require for each $\alpha$ that only finitely many marked orbits contribute to the count, and that the sum of Hecke-weighted local terms vanishes when each coefficient is the degree-$h$ coefficient of $\operatorname{localTerm}(2\alpha)$. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FLefschetz.lean&view=source&end=175#L174)

### L179 OccursInWeight

Take any finite linear combination of words whose value at $\theta$ is $1$. Form a multiplier from the Hecke operators for those same words. Require a Hecke element $b$ for which the product of $b$ and this multiplier fails IsNullHecke in the specified weight. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FLefschetz.lean&view=source&end=181#L179)

### L190 Model.isNullHecke_of_isNullFamily

Fix a regular $b$ and $\alpha$, and let $f$ be the coset function. Take a sufficiently deep level $i$ so that the given vanishing relation and the conditions for all translations in the support of $f$ hold there. For $f(\gamma(z,x))\ne0$, put $B_j=1-2\alpha_j z$ and take $L_j$ to be the preimage of the frame lattice by $B_j$. Integrality of the Hecke support makes $B_j$ preserve the frame lattice. Its matrix on the integral lattice is the identity plus twice an integral matrix, so its determinant is odd and nonzero. The determinant formula for lattice index makes the order of $Q_j=L_j/\Lambda_x$ the product of $\det B_j$ over the complex embeddings.

At a coincidence point of this level, the level-isomorphism condition is equivalent to the corresponding Hecke coset, invariance of the reflection under conjugation, and membership of all marks in $L_j$. Regularity expresses the reflection as the eigenReflection attached to a specified root. Neatness makes the isomorphism unique, so every coincidence point gives one marked orbit. This assignment is independent of the chosen level representative. The Hecke function is invariant under level conjugation, the reflection conjugates with it, and integrality of the level element preserves the lattice conditions. For a fixed orbit, the level cover identifies its fibre with the product of $\prod_j Q_j$ and the deck group. Existence follows by choosing lattice-class representatives and deck transformations. Uniqueness follows from neatness and simple transitivity of the deck action on covering fibres. The model's tangent formula gives the tangent polynomial. The local term at $1$ equals $\prod_j|Q_j|$, since the products of its root factors give the preceding determinants. These are the tangent hypotheses of IsNullFamily, giving a finite coincidence set and a vanishing weighted sum of normalized tangent coefficients.

Every marked orbit that contributes occurs in the image of that finite set, using the zero lattice class and identity deck transformation in its standard fibre. Group the finite sum over the orbits. The lattice index in the fibre cardinality cancels the denominator given by the local polynomial at $1$. The common deck group factor cancels the normalization of the cover. The remaining term is the Hecke-weighted coefficient from countTerm_mk. The vanishing sum gives the equality and finite support required by IsNullHecke. [Lean source](/?file=src%2FLib%2FGeneral%2FGeometry%2FLefschetz.lean&view=source&end=274#L190)
