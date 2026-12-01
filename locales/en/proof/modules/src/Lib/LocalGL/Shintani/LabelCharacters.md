# Character descent on semidirect products and Green's character theorem

The Galois group of the finite field extension $k'/k$ acts on $\mathrm{GL}_m(k')$. The proof constructs twisted-norm representatives in each Galois component and uses fiber averages to show that descent commutes with induction. Torus norms then give lifts of virtual Brauer characters. Orthogonality in the Hall algebra gives irreducible characters for squarefree labels. [Shintani lifting](/proof/notes?file=src%2FLib%2FLocalGL%2FShintani%2FShintaniLifting.lean#l174-shintani_lift_labelchar)

### L23 DescendsOnCoset

Let $\pi:E\to\Gamma$ and $j:G\to E$. Fix $\sigma\in\Gamma$ and write $a=\operatorname{ord}(\sigma)$. Say $h$ descends to $f$ on this component if $h(s)=f(\gamma)$ for every pair $(s,\gamma)$ with $\pi(s)=\sigma$ and $s^a=j(\gamma)$. [Lean source · Definition](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=24#L22)

### L27 conjCount

The function $C_\pi(s,t)$ counts $x\in\ker\pi$ satisfying $xtx^{-1}=s$. Write the count as a sum of complex-valued indicators for use in character inner products. [Lean source · Definition](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=27#L26)

### L31 induceClassFn

For $\rho:E'\to E$ define the induced function by

$$
\left[\operatorname{Ind}_{\rho}h\right](s)
=[E':\ker(\pi\circ\rho)]\,
\underset{t\in E'}{\operatorname{mean}}\,
C_\pi(s,\rho(t))h(t).
$$

The count is real, so putting it in the conjugate-linear first argument of the inner product gives the same formula. A nonzero count requires $(\pi\circ\rho)(t)=\pi(s)$. [Lean source · Definition](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=32#L29)

### L36 IsRootChoice

Root representatives are given by an injection $j:G\to E$ and a map $r:G\to E$. Require $r(\gamma)$ to lie in component $\sigma$ with $r(\gamma)^a=j(\gamma)$ and require $r(v\gamma v^{-1})=j(v)r(\gamma)j(v)^{-1}$. If $x\in\ker\pi$ conjugates $r(\delta)$ to $r(\gamma)$, require $x\in j(G)$. The last clause reduces conjugacy in the fiber to conjugacy in $G$. [Lean source · Structure](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=40#L34)

### L47 conjCount_conj

If $\pi(u)=\pi(y)$, the map $x\mapsto yxu^{-1}$ bijects the conjugators in the kernel. The equation $xtx^{-1}=s$ becomes the corresponding equation with $utu^{-1}$ and $ysy^{-1}$, and $\pi(yxu^{-1})=1$. Its inverse is $x'\mapsto y^{-1}x'u$, so the counts agree. [Lean source · Changing variables](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=49#L46)

### L51 induceClassFn_mem_virtualChars

Assume $\pi\circ\rho$ is onto and $h$ is a linear combination of characters with coefficients in the given semiring. For $y\in E$ choose $u\in E'$ with $\pi(\rho(u))=\pi(y)$. Conjugate the induction average using $u$. By L47 and the class function property of $h$, the induced function is a class function.

Take its inner product with any character $\chi$ of $E$ and exchange the sums. For fixed $t$ and $x\in\ker\pi$ there is exactly the term $s=x\rho(t)x^{-1}$, where $\chi(s)=\chi(\rho(t))$. The count contributes a factor $|\ker\pi|/|E|$, cancelled by $[E':\ker(\pi\circ\rho)]$ because both projections surject onto the same group. The inner product is thus $\langle\chi\circ\rho,h\rangle$. Restriction preserves characters, so this inner product lies in the given coefficient semiring. Apply the character criterion. [The character criterion](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FIrreducibleCharacters.lean#l20-irreducible_criteria_of_isclassfunction) · [Lean source · The class function property and reciprocity](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=58#L51)

### L66 exists_isRootChoice

Let $\sigma$ act semilinearly on a $k'$-algebra $S$, with $j$ identifying the finite group $G$ with the unit group fixed by $\sigma$. Take $A=k'[\mathbb Z/|G|\mathbb Z]$ with cyclic generator $e$ and coefficient action $\widetilde\sigma$. Tameness of the base automorphism transfers along the scalar embedding to the coefficient action on $A$, of period $a=\operatorname{ord}(\sigma)$. Norm surjectivity at congruence level $1$ supplies a preimage $z\in A^\times$ of the fixed unit $e$. For $\gamma\in G$, the assignment $e\mapsto j(\gamma)$ induces a $k'$-algebra map $L_\gamma:A\to S$ since $\gamma^{|G|}=1$. The monomial part of its image is fixed, so $L_\gamma$ intertwines the semilinear actions. Put

$$
r(\gamma)=(L_\gamma(z),\sigma).
$$

Semidirect product multiplication gives $r(\gamma)^a=(L_\gamma(\prod_{i=0}^{a-1}\widetilde\sigma^i z),1)=(j(\gamma),1)$. Since $L_\gamma(z)$ is polynomial in $j(\gamma)$, it belongs to every $k'$-subalgebra containing $j(\gamma)$ and transforms by conjugation when $j(\gamma)$ does.

If $(u,1)$ conjugates $r(\delta)$ to $r(\gamma)$, take $a$-th powers to get $u j(\delta)u^{-1}=j(\gamma)$. The polynomial relation gives $L_\gamma(z)=uL_\delta(z)u^{-1}$. The semidirect product conjugation formula also gives $L_\gamma(z)=uL_\delta(z)\sigma(u)^{-1}$. Cancelling units gives $u=\sigma(u)$, hence $u\in j(G)$. [Surjectivity of the norm](/proof/notes?file=src%2FLib%2FGaloisRep%2FHilbert90%2FTameDescent.lean#l170-istameatlevelexists_norm) · [Lean source · Constructing and checking the root representatives](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=85#L64)

[Lean source](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=87#L66)

### L89 Finiteness of the semidirect product

The underlying set is in bijection with $G\times\Gamma$, which is finite because both factors are finite. [Lean source](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=89#L89)

### L91 finMean_ite

Replace $w$ by $u$ on the identity component. The change in the average comes only from $|G|$ points and equals $\big(\operatorname{mean}_G u(g,1)-\operatorname{mean}_G w(g,1)\big)/|\Gamma|$. Add it to the full-group average of $w$. [Lean source · Separating the identity component](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=93#L91)

### L98 IsIrrChar.extend_semidirect

Let $Y$ be a $\Gamma$-invariant irreducible character of $G$ and $\Phi$ an integral virtual character of the semidirect product. Put $N=|\Gamma|$ and $Z=\Phi|_G$. Assume $N\langle\Phi,\Phi\rangle=\langle Z,Z\rangle+N-1$ and $\langle Y,Z\rangle=1+Nm$ with $m\in\mathbb Z$. Define $\Psi$ to be $Y$ on the identity component and $\Phi$ elsewhere. It is a class function. L91 gives $\|\Psi\|^2=1$ and $\Psi(1)=Y(1)>0$.

For the irreducibility criterion take $I$ to be $Y$ on the identity component and zero elsewhere, so $\langle I,\Psi\rangle=1/N$. Let the test character $\chi$ satisfy the criterion's nonzero inner product and translation conditions, and set $X=\chi|_G$. For $y\in G$ change variables and use the character inner product identity for $Y$ to obtain

$$
\langle \chi,I(\,\cdot\, y)\rangle
=\frac1N\overline{\langle Y,X(\,\cdot\, y^{-1})\rangle}
=\langle\chi,I\rangle\,\frac{Y(y)}{Y(1)}.
$$

The translation condition of the criterion thus gives $X=(\chi(1)/Y(1))Y=nY$, with integer multiplicity $n=\langle Y,X\rangle$. Separate the identity component again to get

$$
\langle\chi,\Psi\rangle
=\langle\chi,\Phi\rangle+\frac{n-n(1+Nm)}{N}
=\langle\chi,\Phi\rangle-nm\in\mathbb Z.
$$

Thus $\Psi$ satisfies the irreducibility criterion. [Proof of the irreducibility criterion](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FIrreducibleCharacters.lean#l20-irreducible_criteria_of_isclassfunction) · [Lean source · Replacing the identity component and testing inner products](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=113#L95)

### L118 IsRootChoice.apply_emb_eq_one

Project the identity $j(\gamma)=r(\gamma)^a$ to get $\pi(j(\gamma))=\sigma^a=1$. Thus $j(G)$ lies in the kernel. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=118#L117)

### L120 IsRootChoice.classInner_eq_fibre_mean

Write $K=\ker\pi$. Choose a left coset representative $x$ for each class in $K/j(G)$ and send $([x],\gamma)$ to $x r(\gamma)x^{-1}\in\pi^{-1}(\sigma)$. If two images agree, the quotient of the representatives conjugates the two roots and belongs to $j(G)$. The two cosets and hence their chosen representatives agree. Taking $a$-th powers and using injectivity of $j$ gives equality of $\gamma$. The map is injective. It has $[K:j(G)]|G|=|K|$ inputs and the fiber has $|K|$ elements, proving bijectivity.

Every $s$ is therefore conjugate to a root representative by a kernel element. If $h,g$ are invariant under kernel conjugation and descend respectively to $f,f'$, their inner product integrand at $( [x],\gamma )$ is $\overline{f(\gamma)}f'(\gamma)$. Thus the fiber average equals the inner product on $G$. Extending by zero outside the fiber and averaging over $E$ requires the factor $[E:K]$, the normalization in the source. [Lean source · The coset bijection and the fiber average](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=135#L120)

### L138 IsRootChoice.restrict_subgroup

Let $H\le E$ and set $H_0=j^{-1}(H)$, assuming $r(H_0)\subset H$. Restrict the power and conjugation identities to $H_0$. A kernel conjugator in $H$ lies in $j(G)$ by the ambient condition and therefore lies in $j(H_0)$. This verifies the restricted root representatives. [Lean source · Restriction](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=140#L137)

### L142 IsRootChoice.descendsOnCoset_comp

Let $g$ be invariant under kernel conjugation and suppose $s^a=j(\gamma)$. Since $s$ commutes with its power, it belongs to $H=Z_E(j(\gamma))$. For each $\delta$ commuting with $\gamma$, equivariance makes $r(\delta)$ commute with $j(\gamma)$. Apply L138 and L120 in $H$ to write $s=xr(\delta)x^{-1}$ with $x\in H\cap\ker\pi$. Taking $a$-th powers gives $j(\gamma)=xj(\delta)x^{-1}$. Since $x$ centralizes $j(\gamma)$, $j(\delta)=j(\gamma)$ and hence $\delta=\gamma$. Thus $g(s)=g(r(\gamma))$, giving descent. [Lean source · The fiber bijection within the centralizer](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=147#L142)

### L149 DescendsOnCoset.induce

Let $\rho:E'\to E$ be compatible with $j':G'\to E'$ and $j:G\to E$ through $\rho_0:G'\to G$, with root representatives on both sides. Suppose $h$ descends to $f$ and the class function $F$ satisfies $\langle F,\chi\rangle=\langle f,\chi\circ\rho_0\rangle$ for every class function $\chi$. We show that $\operatorname{Ind}_\rho h$ descends to $F$.

Take $\pi(s)=\sigma$ and $s^a=j(\gamma)$. The induction count uses only the part of $E'$ projecting to $\sigma$. L47 gives kernel-conjugation invariance of the count. By L142 its descent in this fiber of $E'$ is $\delta\mapsto C_\pi(s,r(\rho_0(\delta)))$. Apply L120 to reduce the induction average to $G'$. Then replace $s$ by $r(\gamma)$ using L142. By the root conjugator condition the count is

$$
\#\{v\in G:v\rho_0(\delta)v^{-1}=\gamma\}.
$$

In reciprocity take $\chi$ to be $\eta\mapsto\#\{v\in G:v\eta v^{-1}=\gamma\}$ and conjugate the identity. Averaging the count over $G$ and using the class invariance of $F$ gives the induced value $F(\gamma)$. [Lean source · Fiber averaging and compatibility of descent with induction](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=166#L149)

### L171 simClassOf_submatrix

Reindexing rows and columns by the same bijection conjugates the linear operator by the coordinate isomorphism. Thus the similarity class is unchanged. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=172#L171)

### L174 exists_eq_evalGL

Two invertible matrices in the same similarity class are conjugated by a linear automorphism, an element of the general linear group. A class function $Y$ therefore factors through the similarity class map. Extend arbitrarily outside its image to obtain a Hall function $X$ restricting to $Y$ on $\mathrm{GL}_n$. [Lean source · Factoring through similarity classes](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=178#L174)

### L182 classInner_evalGL_prod

Let $P$ stabilize the flag with blocks $a$ of sizes $n_a$. Let $F_a$ be Hall functions and $Y$ a class function on the general linear group. Take the rank $n_a$ part of each $F_a$. The inner product of their Hall product with $Y$ equals

$$
\underset{p\in P}{\operatorname{mean}}
\left(\prod_a\overline{F_a(p_a)}\right)Y(p),
$$

where $p_a$ is the diagonal block. Induct on the number of blocks. For the empty family the rank is zero. Split off the maximal block. The skew-operator expression for the graded Hall pairing averages over the two diagonal operators and an arbitrary off-diagonal block. Induction identifies the remaining factor with an average over its parabolic group. A matrix in $P$ is equivalent to a parabolic matrix on the remaining blocks, an invertible matrix on the maximal block, and an arbitrary block between them. Substitute this bijection and use L171 for the reindexing to obtain the displayed average. [Lean source · Induction and block parameterization](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=204#L179)

### L212 galActionGL

Applying a field automorphism entrywise preserves matrix multiplication and the identity. Its inverse is the inverse automorphism, giving an action of the Galois group by automorphisms of $\mathrm{GL}_n(k')$. [Lean source · Definition](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=213#L212)

### L216 GalSemidirect

The entrywise action defines $\mathrm{GL}_n(k')\rtimes\operatorname{Gal}(k'/k)$. Identify the identity Galois component with $\mathrm{GL}_n(k')$. [Lean source · Definition of the semidirect product](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=216#L215)

### L223 HasFixedField

The field $k_0$ is fixed by $\sigma$ when the image of $k_0\to k'$ is precisely the set of elements fixed by $\sigma$. [Lean source · Definition](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=223#L220)

### L227 DescendsTo

Say $\Phi$ on the semidirect product descends to the Hall function $X$ on $k_0$ if the following holds for every $\sigma$ with fixed field exactly $k_0$. When $s$ is in component $\sigma$ and $s^{\operatorname{ord}(\sigma)}$ equals the image of $\gamma\in\mathrm{GL}_n(k_0)$, require $\Phi(s)=X(\gamma)$. [Lean source · Definition](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=228#L225)

### L234 HasCommonLift

In the chosen coordinates a common lift means a semidirect product virtual character with coefficients in $Z$ descending to $F$ over the base and $F'$ over the extension. [Lean source · Definition](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=234#L232)

### L238 Lift

The lifting relation requires a common lift on $m$-dimensional coordinates for every natural-number rank $m$. Each rank can use its own witness. [Lean source · Definition](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=238#L236)

### L245 Lift.exists_descendsTo

Reindex any finite coordinate set by a bijection to the standard $m$-element set. The resulting general linear group isomorphism is Galois-equivariant, so it pulls back the semidirect product virtual character of this rank. It preserves powers and projections, and L171 preserves Hall function values. Thus both descent equations hold. [Lean source · Pullback and reindexing](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=249#L242)

### L251 evalGL_conj

Conjugation in the general linear group changes the basis of the linear operator and preserves its similarity class. Every Hall function restricts to a class function. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=252#L251)

### L254 exists_isRootChoice_GL

Apply L66 to the matrix algebra. An invertible matrix fixed by $\sigma$ has all entries in the image of $k_0$, and its determinant is still nonzero after descending to $k_0$. The converse follows from the fixed-field condition. Hence the fixed unit group is the image of $\mathrm{GL}_n(k_0)$. The entrywise action is semilinear, and L66 also ensures that root representatives preserve membership in a specified subalgebra. [Lean source · Identifying fixed units and checking semilinearity](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=260#L254)

### L264 DescendsTo.iff_comp_inl_eq_evalGL

If an automorphism has all of $k'$ as its fixed field, it is the identity. Its order is $1$, so the descent condition is exactly $\Phi(g,1)=F'(g)$. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=265#L264)

### L267 Lift.exists_lift_of_descendsTo

Suppose each rank has a semidirect product virtual character $\Phi_m$ descending to $F$. Its restriction to the identity component is still a virtual character and hence a class function. Extend each restriction to a Hall function by L174. Define $G(c)$ using the extension for $\dim c$ at $c$. By L264, each $\Phi_m$ descends to the values of $G$ in rank $m$. This gives a lift in every rank. [Lean source · Assembling the rankwise lifts](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=272#L267)

### L277 exists_descendsTo_of_gal_trivial

Assume the Galois group is trivial and $F'$ is a virtual character whose restriction to the embedded base group is $F$. Pull $F'$ back along the first projection to obtain $\Phi$. The sole component is the identity and the power is one, so the two descent conditions follow from the definition of $F'$ and the given agreement. [Lean source · Construction](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=281#L274)

### L284 Lift.rankPart_of_descendsTo

If $F,F'$ have a common lift in rank $m$, use that character in this rank. Restricting both to rank $m$ gives zero in every other rank, witnessed by the zero virtual character there. [Lean source · Taking witnesses by rank](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=285#L283)

### L287 Lift.lift_constOne

Use the trivial character on each rank's semidirect product. It has value $1$ on every component and descends to both constant functions. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=287#L287)

### L289 Lift.one

The Hall unit is the rank-zero component of the constant function. Use its lift from L287 and take the rank restriction by L284. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=289#L289)

### L291 Lift.evalGL_mem_virtualChars

Both Hall functions $F,G$ here are over $k$, with lifting for the trivial extension $k/k$. Obtain the witness in the chosen coordinates by L245. By L264 its restriction to the identity component agrees with $F$ on $\mathrm{GL}_n(k)$. Pullback along the inclusion preserves virtual characters. [Lean source · Restricting a virtual character](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=293#L291)

### L295 Lift.sub

The coefficient ring has additive inverses, so subtract the semidirect product witnesses in each rank. The pointwise descent identities make the difference descend to $F-G$ and $F'-G'$. [Lean source · Subtracting the lifts](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=296#L295)

### L302 Lift.mul

Suppose $F$ lifts to $F'$ and $G$ to $G'$. In rank $m$, for each split $m=a+(m-a)$ take the semidirect product of the two-block parabolic with the Galois group. Pull the two lifts back along the diagonal block maps and multiply pointwise. Tensor products give multiplication of characters, so the product is a virtual character. Induce it to the full semidirect product and sum over $a$ to get the candidate lift.

Check descent over the base and extension. By L254 the representatives stay in the block upper triangular algebra of the original block matrix. Use L138 to restrict to the parabolic. The block maps preserve powers, so the product descends by descent in each block. L149 transfers descent to induction, and L182 identifies the result with the block term in Hall multiplication. Summing over all dimensions of stable subspaces gives $F*G$ and $F'*G'$. [Lean source · Constructing the block induction sum and checking descent](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=318#L299)

[Lean source](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=319#L302)

### L321 Lift.mulMu

Write $\mathbf1$ for the constant function, $1$ for the Hall unit, and $\mu$ for the Hall inverse of $\mathbf1$. The rank-zero part of $1-\mathbf1$ vanishes, so its $m+1$-th Hall power vanishes through rank $m$. The finite geometric sum identity gives

$$
\sum_{i=0}^m(1-\mathbf1)^i
=\mu-(1-\mathbf1)^{m+1}*\mu,
$$

This finite sum equals $\mu$ in rank $m$. Each summand lifts by Hall products, sums, and differences, giving a common virtual character witness for the Möbius functions in rank $m$. Multiply this witness pointwise by the witness for $F,F'$ to get descent to $F\mu,F'\mu$. [Lean source · Truncation and pointwise multiplication](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=326#L321)

### L328 Lift.rankPart_mulMu_mul_constOne

First multiply pointwise by $\mu$ using L321. Then take the Hall product with the constant function by L302 and the rank $m$ part by L284. If $m$ is even the sign is $1$. If $m$ is odd negate the lift to multiply both functions by $(-1)^m$. [Lean source · Taking the sign by parity](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=333#L328)

[Lean source](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=335#L328)

### L336 exists_norm_char_semidirect

Let the Galois group act on $S^\times$ through $\alpha$ and let $\nu:S\to\mathbb C$ be a multiplicative homomorphism. Set

$$
\vartheta(t,\sigma)
=\prod_{\tau\in\operatorname{Gal}(k'/k)}\nu(\alpha(\tau)t).
$$

In semidirect multiplication $\alpha(\sigma)$ permutes the factors by $\tau\mapsto\tau\sigma$. Thus $\vartheta$ is multiplicative and gives a one-dimensional character. If $\sigma$ has fixed field $k$, it generates the Galois group, so the product is the value of $\nu$ on the unit component of $s^{\operatorname{ord}(\sigma)}$. When that power equals the image of $u$, it gives $\vartheta(s)=\nu(u)$, the descent relation. [Lean source · The norm character and periodic products](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=344#L335)

### L352 simClassOf_leftMulMatrix

For a basis $b$ of the finite algebra $A$, the coordinate isomorphism sends left multiplication $x\mapsto tx$ to its matrix $\operatorname{Mat}_b(t\cdot)$. The similarity class is preserved. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=354#L351)

### L363 exists_torus_induced_descendsTo

Suppose $[L:k]=m$, set $D=k'\otimes_k L$, and take a $k'$-algebra map $\phi:D\to K$ and a multiplicative character $\theta$. Extend a basis of $L/k$ to a basis of $D/k'$. Use left multiplication matrices to embed $D^\times$ in $\mathrm{GL}_m(k')$. In the extended basis the Galois action is entrywise on coefficients, so the embedding is equivariant. By L336, $\theta\circ\phi$ gives a norm character on $D^\times\rtimes\operatorname{Gal}(k'/k)$. Induce it to obtain the semidirect product character $\Phi$. Nonnegative integer combinations of characters represent characters by direct sums.

For $\sigma$ with fixed field $k$, the fixed vectors in the extended basis are $1\otimes L$ and the fixed units are the image of $L^\times$. The norm character descends to $u\mapsto\theta(\phi(1\otimes u))$. By L149 descent of $\Phi$ is computed by torus induction reciprocity over the base field. The torus average for the cuspidal function identifies the pairing with the rank $m$ pairing of $C_\theta\mu$, so $\Phi$ descends to $C_\theta\mu$. [The torus inner product formula](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean#l81-rankinner_greencuspidal_mulmu) · [Lean source · Construction and fixed units over the base field](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=388#L359)

Use the identity component over the extension. Its restriction is the induced norm character from $D^\times$. Suppose the candidate $X$ satisfies the following for each Hall function $B$

$$
\langle X,B\rangle_m
=\underset{t\in D^\times}{\operatorname{mean}}
\overline{\theta\left(\phi\left(\prod_\tau\tau t\right)\right)}\,B(m_t),
$$

where $m_t$ denotes the similarity class of left multiplication by the element. By L174 every general linear class function is available as a test. Induction reciprocity in L149 then gives descent of $\Phi$ to $X$. [Lean source · Reciprocity over the extension field](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=388#L379)

### L392 exists_lift_brauerLift

Write $C=C_\theta$ for the cuspidal function, $B=B_\theta$ for the Brauer root sum, $\mathbf1$ for the constant function, and $\mu$ for the Möbius function. Use $C=(B\mu)*\mathbf1$ and $C*\mathbf1=-B$, with juxtaposition by $\mu$ denoting pointwise multiplication. In each positive rank L363 chooses a finite field $L$ of the required degree, and algebraic closedness of $K$ gives the map $\phi$. This gives a witness for $C\mu$. At rank zero $C=0$. Assemble the witnesses in all ranks by L267. [Hall multiplication of the cuspidal and constant functions](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalFunction.lean#l98-hallgreencuspidal_mul_constone)

Now inductively construct a liftable $J$ satisfying $J=-C$ through the specified low ranks. The condition below rank zero is empty, so start with $J=\mathbf1$. Suppose $E=C+J$ vanishes in ranks $<m$. Define

$$
J_{\mathrm{new}}
=\left(C\mu-\big(J*\mathbf1-J\big)\mu\right)*\mathbf1 .
$$

By L295, L302, and L321 the expression lifts. Substitute $J=-C+E$ and use the two identities above to obtain

$$
J_{\mathrm{new}}=-C-\big((E*(\mathbf1-1))\mu\big)*\mathbf1.
$$

Since $\mathbf1-1$ has zero rank-zero part, the error $E*(\mathbf1-1)$ vanishes in ranks $\le m$. Pointwise multiplication by $\mu$ preserves vanishing, and Hall multiplication cannot lower the smallest possible rank. Thus $J_{\mathrm{new}}=-C$ in ranks $\le m$. Choose a witness for each rank after reaching it and assemble a lift of $-C$ by L267. Hall multiplication by $\mathbf1$ then gives a lift of $B$. [Lean source · Induction through the ranks and the Brauer lift](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=404#L391)

### L416 labelChar_X_sub_C

Let $x_\chi$ be the named unit for multiplicative character $\chi$. For the linear label $P=X-x_\chi$ only rank one contributes. In rank one the Möbius value is $-1$, and Hall multiplication by $\mathbf1$ preserves the first nonzero rank. Thus $C_{\theta_{x_\chi}}$ equals $-\chi$ in this rank. The sign $(-1)^1$ in $\tau_P$ gives $\chi(g)$. In rank one $g=\det g$, so this is the rank-one determinant character. [Lean source · Computing the rank-one label](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=424#L414)

### L429 IsLabel.exists_eq_prod_of_splits

Suppose each root $x$ of label $c$ satisfies $x^{|k|}=x$. The Frobenius orbit of a root of any monic irreducible factor $P$ has length $\deg P$. The fixing condition makes this length divide $1$. Hence every factor is $X-a_i$. Since $c(0)\ne0$, all $a_i$ are nonzero. The character naming bijection gives $\chi_i$ with $a_i=x_{\chi_i}$. Index these factors by $\deg c=r$ to get the product. [Lean source · Factoring into irreducible labels](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=433#L427)

### L435 rankPart_labelChar

The function $\tau_P$ of an irreducible factor $P$ is concentrated in rank $\deg P$. The Hall product pairs stable subspaces with quotients, whose dimensions add. The factor degrees sum to $r$, so $\Xi_c$ is concentrated in rank $r$ and taking this rank part preserves the function. [Lean source · The ranks of the Hall product](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=439#L435)

### L441 skew_greenTau_labelChar_eq_zero

Let $\tau_P$ correspond to the irreducible label $P$ with $d=\deg P$. Since $\tau_P$ is cuspidal, its skew operator $\operatorname{skew}(d,\tau_P,-)$ is a derivation of Hall multiplication. If $P\nmid c$, $P$ differs from every factor of $c$. For a single factor of the same rank the operator vanishes by Green orthogonality. For a different rank it vanishes by purity and cuspidality. It kills the rank-zero unit as well. By the derivation rule it annihilates $\Xi_c$. [Orthogonality of single factors](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FGreenTau.lean#l71-rankinner_greentau) · [Lean source · Expanding the skew operator](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=443#L441)

### L445 rankInner_labelChar_mul_constOne

If $c(1)\ne0$, each irreducible factor $P$ satisfies $P(1)\ne0$. For $\langle\Xi_c,A*\mathbf1\rangle_r$ use the adjunction for Hall multiplication to move each $\tau_P$ from the first argument to a skew operator on the second. By the derivation rule and $\operatorname{skew}(d,\tau_P,\mathbf1)=0$ every step acts only on $A$ and retains $\mathbf1$ on the right. At rank zero $\mathbf1$ takes value $1$, giving $\langle\Xi_c,A\rangle_r$. [Lean source · Applying adjunction and the vanishing on constants to each factor](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=447#L445)

### L453 rankInner_labelChar

Let $c,c'$ both be labels of degree $r$. If $r=0$ both labels are $1$ and the inner product is $1$. Otherwise take an irreducible factor $P$ of $c$ and write $c=P b$. Hall adjunction rewrites $\langle\Xi_c,\Xi_{c'}\rangle_r$ as the pairing of $\Xi_b$ and $\operatorname{skew}(\deg P,\tau_P,\Xi_{c'})$. If $P\nmid c'$, L441 makes the result zero.

If $P\mid c'$, write $c'=P b'$. Squarefreeness gives $P\nmid b'$, so the derivation term acting on $\Xi_{b'}$ vanishes. The term acting on $\tau_P$ yields the rank-zero unit by $\langle\tau_P,\tau_P\rangle_{\deg P}=1$ and leaves $\Xi_{b'}$. Induction gives $\langle\Xi_b,\Xi_{b'}\rangle=1$ exactly when $b=b'$ and zero otherwise. This proves $\langle\Xi_c,\Xi_{c'}\rangle_r=\mathbf1_{c=c'}$. [Lean source · Adjunction, squarefreeness, and induction](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=459#L449)

### L466 IsLabel.isIrrChar_labelChar

Let $c$ have degree $n$. Each $\tau_P$ is obtained by multiplying the Brauer sum pointwise by $\mu$, taking its Hall product with $\mathbf1$, and applying the rank and sign. L392 and L328 give integral virtual character lifts of these factors, and L302 lifts their product. Take the trivial field extension. By L291, $\Xi_c$ is an integral virtual character on $\mathrm{GL}_n(k)$.

By L453 its squared character norm is $1$. In its irreducible expansion the integer coefficients have sum of squares $1$, so just one coefficient is nonzero and is $1$ or $-1$. The Green degree formula makes the value at the identity nonnegative, ruling out the negative sign. Thus $\Xi_c$ is irreducible. [Green's degree formula](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FLabelDegree.lean#l35-labelchar_degree_bounds) · [Lean source · Lifting the product and testing irreducibility](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=473#L462)

### L478 lift_labelChar_self

In $k'/k=k/k$ the Galois group is trivial. The rank-$r$ function $\Xi_c$ is a character by L466, so L277 gives a common lift with natural-number coefficients in that rank. By L435 it is concentrated there, and L284 extends the lift to all ranks. [Lean source · A nonnegative integral lift for the trivial extension](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=480#L475)

### L482 skew_detChar_labelChar_eq_zero

If $c(x_\chi)\ne0$, the linear polynomial $X-x_\chi$ does not divide $c$. By L416 the rank-one determinant character is the character of that linear label. L441 now gives zero for the skew operator. [Lean source · Reducing to nondivisibility by a linear factor](/?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean&view=source&end=484#L482)
