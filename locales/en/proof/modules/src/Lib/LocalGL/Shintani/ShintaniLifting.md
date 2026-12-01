# Shintani lifting for finite general linear groups

A character of the Galois semidirect product relates the base and extension characters. Its restriction to the identity Galois component gives the extension character. On a component with fixed field equal to the base field, its values descend by the twisted norm.

### L23 sum_evalGL_prod_eq_zero_iff

Let $P$ be a block parabolic subgroup. Let $\Xi_P$ be the product of the block characters at their respective ranks and put $\Xi=\operatorname{Ind}_P^G\Xi_P$, also given by the corresponding Hall product. Take the cyclic space spanned by the vectors $A_xv$. The relation $A_gA_xv=A_{gx}v$ defines a representation on this space. Write $I=\sum_g\overline{\Xi(g)}g$. Since $\Xi$ is a class function, $I$ is central. It annihilates the initial generator exactly when it annihilates every $A_xv$.

By the character averaging criterion, $I$ vanishes on the cyclic space exactly when the character of that space has inner product zero with $\Xi$. Frobenius reciprocity turns this into the inner product of $\Xi_P$ with the character restricted to $P$. The same averaging criterion now gives $\sum_{p\in P}\overline{\Xi_P(p)}A_{py}v=0$ for every $y$. The steps are reversible, proving the equivalence with vanishing of the original group average. [Character criterion for vanishing of a group algebra element](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FIrreducibleCharacters.lean#l63-ischargroupalgelem_eq_zero_iff) · [Lean source · Use the cyclic representation and reciprocity](/?file=src%2FLib%2FLocalGL%2FShintani%2FShintaniLifting.lean&view=source&end=38#L20)

### L45 evalGL_detChar

In a similarity class of dimension $n$, the constant term of the characteristic polynomial times $(-1)^n$ is the determinant. Substitution in the definition of $\mathrm{detChar}$ gives value $\chi(\det g)$ on the general linear group. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FShintani%2FShintaniLifting.lean&view=source&end=46#L44)

### L57 exists_isChar_descendsTo_labelChar

Let $P$ be an irreducible label of degree $d$ over $k$, with root $x$ and a finite field extension $L/k$ of degree $d$. Write $q=|k|$, $m=[k':k]$, $g=\gcd(d,m)$ and $N=k'(x)$. List the roots of $P$ as $x^{q^a}$. Frobenius over $k'$ increases $a$ by $m$. This gives $g$ orbits of size $d/g=[N:k']$. Choose orbit representatives $a_j$, one for each irreducible factor of $P$ over $k'$.

Expand the rank inner product of the extension label by irreducible factors. Each factor gives a torus average over $N^\times$ with the character named by $x^{q^{a_j}}$. Apply block averaging reciprocity to the Hall product and the block averaging formula for $B\mu$. The diagonal restriction and the quotient Möbius factor separate, giving the product average over the tori. Write $\Xi'$ for the label function over $k'$ and set $\vartheta_j=\theta_{x^{q^{a_j}},|N|}$. Then

$$
(-1)^d\langle \Xi', B\mu\rangle_d
=
\underset{(u_j)\in\prod_j N^\times}{\operatorname{mean}}
\left(\prod_j\overline{\vartheta_j(u_j)}\right)B(m_{(u_j)}),
$$

Here $m_{(u_j)}$ is scalar multiplication in each direct summand. The sign $(-1)^d$ comes from adding the degrees of the irreducible factors. [Torus averaging formula](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean#l81-rankinner_greencuspidal_mulmu) · [Lean source · Break the average into irreducible factors](/?file=src%2FLib%2FLocalGL%2FShintani%2FShintaniLifting.lean&view=source&end=75#L61) · [Lean source · Induction step](/?file=src%2FLib%2FLocalGL%2FShintani%2FShintaniLifting.lean&view=source&end=116#L103)

The finite field tensor product $k'\otimes_k L$ splits as $\prod_jN$. In the component indexed by the orbit representative use the embedding of $L$ to $k(x)$ followed by the $-a_j$th power of the $q$-Frobenius. Write $\Phi$ for $q$-Frobenius on $N$. If $t$ has components $u_j$, multiply the $k'/k$ Galois conjugates of $t$ and evaluate at the zeroth embedding to get

$$
\prod_j\prod_{i=0}^{m/g-1}\Phi^{a_j+di}(u_j)
=\prod_j\operatorname{Nm}_{N/k(x)}(u_j)^{q^{a_j}}.
$$

The exponents $a_j+di$ give every residue modulo $m$ exactly once. The $a_j$ enumerate the classes modulo $g$, and $d/g$ is coprime to $m/g$. The norm formula for named characters gives value $\prod_j\vartheta_j(u_j)$ under $\theta_x$ on the product. The descent theorem for the induced torus gives a semidirect-product character descending to $C_{\theta_x}\mu$ over the base field. The inner product of its extension restriction with any $B$ is the norm average above. Comparing inner products identifies the restriction as $(-1)^d\Xi'\mu$, proving the two descent relations. [Lean source · Decompose the tensor product, compute the norm and compare both descents](/?file=src%2FLib%2FLocalGL%2FShintani%2FShintaniLifting.lean&view=source&end=102#L76) · [Descent theorem for the induced torus](/proof/notes?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean#l363-exists_torus_induced_descendsto)

[Lean source](/?file=src%2FLib%2FLocalGL%2FShintani%2FShintaniLifting.lean&view=source&end=116#L57)

### L121 labelChar_gal_map

Let $\sigma$ act on $k'$ by the $q^a$ power. Applying $\sigma$ to the coefficients sends matrix roots to their $q^a$ powers. For an irreducible label $P$ with root $x$, the polynomial $\sigma P$ has root $x^{q^a}$. The naming identity $\theta_x(z^{q^a})=\theta_{x^{q^a}}(z)$ moves the action to the label. The stable subspaces and quotient sums also reindex bijectively by $\sigma$, so the covariance is preserved by Hall multiplication. Induction on the irreducible label factors gives $\Xi_c(\sigma g)=\Xi_{\sigma c}(g)$. [Powers of the naming root and the cuspidal function](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FGreenTau.lean#l47-rankpart_greencuspidal_pow) · [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FShintani%2FShintaniLifting.lean&view=source&end=135#L118)

### L141 lift_detChar

Suppose the naming unit of the extension character $\chi'$ is the image of the naming unit of $\chi$. Norm compatibility gives $\chi'=\chi\circ\operatorname{Nm}_{k'/k}$. Define the one-dimensional character of the semidirect product by

$$
(g,\sigma)\longmapsto\chi(\operatorname{Nm}_{k'/k}(\det g))
$$

The field norm is invariant under $\sigma$, so the displayed function is multiplicative. Restriction to $\sigma=1$ gives $\chi'\circ\det$. If the fixed field of $\sigma$ is $k$, the determinant of the full-cycle power in the semidirect product is the norm of $\det g$. Thus the character descends to $\chi\circ\det$ over the base field. This gives a lift by true characters in every rank. [Naming of characters and the norm](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean#l48-thetachar_eq_apply_norm_pow) · [Lean source · Construct the lift](/?file=src%2FLib%2FLocalGL%2FShintani%2FShintaniLifting.lean&view=source&end=150#L137)

### L155 fixed_eq_range_iff_ne_one

An extension of prime degree has only the two endpoint fields as intermediate fields. A nonidentity automorphism has a proper fixed field and hence fixes exactly the base field. The identity fixes the whole extension, proving the equivalence. [Lean source · Proof](/?file=src%2FLib%2FLocalGL%2FShintani%2FShintaniLifting.lean&view=source&end=157#L152)

### L159 DescendsTo.card_mul_classInner

Assume the extension degree is prime and the Galois group has $N$ elements. Group the semidirect-product character inner product by Galois component. Multiplying by $N$ gives the sum of the normalized inner products on the components. The identity component gives the inner product of the two restrictions. By L155 every other component has fixed field the base field. Descent and the twisted-norm fiber average give the same base-field rank inner product $\langle F,G\rangle$ on each of the $N-1$ remaining components. Thus

$$
N\langle\Phi,\Psi\rangle=
\langle\Phi|_{\mathrm{GL}(k')},\Psi|_{\mathrm{GL}(k')}\rangle+
(N-1)\langle F,G\rangle.
$$

[Lean source · Average over the Galois components](/?file=src%2FLib%2FLocalGL%2FShintani%2FShintaniLifting.lean&view=source&end=168#L159)

### L174 shintani_lift_labelChar

Assume the finite field extension $k'/k$ has prime degree and the naming character is faithful. Hall multiplication commutes with lifting. Induction on the irreducible factorization reduces to a monic irreducible factor $P$. If $P$ has root $1$ then $P=X-1$ and L141 gives the result for the trivial determinant character. Otherwise $P(1)\ne0$. Put $d=\deg P$ and $N=[k':k]$. Let $F=\Xi_P$ and $Y=\Xi_{P'}$ be the base and extension characters, where $P'$ is the image of $P$ under change of coefficients. Both labels are squarefree, so Green's character theorem gives irreducibility. By L121, $Y$ is Galois invariant.

**Obtain a virtual character and compare inner products.** For the root-named character $\theta$ of $P$, take a virtual character lift $\beta$ of the Brauer-root sum $B_\theta$. Write $B'$ for its extension restriction. Pointwise multiplication by the Möbius function and Hall multiplication by the constant function give a virtual character $\Phi$ descending to $F$. Its extension restriction is the degree $d$ component

$$
Z=(-1)^d\bigl((B'\mu')*\mathbf1\bigr)_d.
$$

Since $\langle F,F\rangle=1$, L159 applied to $\Phi$ gives $N\langle\Phi,\Phi\rangle=\langle Z,Z\rangle+N-1$. [Lean source · Construct the virtual character and compute the first inner product](/?file=src%2FLib%2FLocalGL%2FShintani%2FShintaniLifting.lean&view=source&end=186#L174)

**Compare multiplicities after restriction.** By L57 a true character $J$ descends to $C_\theta\mu$ and restricts to $(-1)^dY\mu'$. Apply L159 to $J,\beta$. Because $P(1)\ne0$, the constant Hall factor $\mathbf1$ can be removed when pairing with $F$ or $Y$. The Möbius function is real, so pointwise multiplication by it can move across the inner product. From $C_\theta=(B_\theta\mu)*\mathbf1$, the base term $\langle C_\theta\mu,B_\theta\rangle$ is $\langle F,F\rangle=1$. Similarly the extension term $(-1)^d\langle Y\mu',B'\rangle=\langle Y,Z\rangle$. Hence

$$
N\langle J,\beta\rangle=\langle Y,Z\rangle+N-1.
$$

Since $J$ is a character and $\beta$ an integral virtual character, $\langle J,\beta\rangle$ is an integer. This gives $\langle Y,Z\rangle\equiv1\pmod N$. [Removal of the constant Hall factor](/proof/notes?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean#l445-rankinner_labelchar_mul_constone) · [Lean source · Obtain the multiplicity congruence](/?file=src%2FLib%2FLocalGL%2FShintani%2FShintaniLifting.lean&view=source&end=195#L183)

The two inner product conditions and Galois invariance of $Y$ give the semidirect-product extension criterion. Replace the values of $\Phi$ on the identity component by $Y$ and keep the values of $\Phi$ on the other components. The new function is a genuine irreducible character. It still descends to $F$ on the nonidentity components and restricts to $Y$ on the identity component, giving a lift by true characters. Multiply the lifts of the factors to obtain the result for the original label. [Semidirect-product extension criterion](/proof/notes?file=src%2FLib%2FLocalGL%2FShintani%2FLabelCharacters.lean#l98-isirrcharextend_semidirect) · [Lean source · Extend the character and handle the trivial factor](/?file=src%2FLib%2FLocalGL%2FShintani%2FShintaniLifting.lean&view=source&end=197#L187)

[Lean source](/?file=src%2FLib%2FLocalGL%2FShintani%2FShintaniLifting.lean&view=source&end=197#L174)
