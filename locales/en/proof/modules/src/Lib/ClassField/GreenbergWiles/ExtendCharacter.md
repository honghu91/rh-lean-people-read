# Kernel–cokernel indices, counting equivariant maps, and extending homomorphisms

## The index of kernel and cokernel

### L24 cokerKerIndex

For an abelian-group homomorphism $f:A\to B$, write $q(f)=\#(B/f(A))/\#\ker f$. Use Lean's natural-number cardinality, which is the number of elements for a finite group and $0$ for an infinite group. Division by $0$ in the rationals is defined to be $0$. Hence $q(f)\ne0$ precisely when the kernel and cokernel are both finite. [null](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean&view=source&end=24#L22)

### L26 cokerKerIndex_comp

Let $f:A\to B$ and $g:B\to C$. Write $R=\operatorname{im} f$ and $K=\ker g$. The map $g$ induces $B/(R+K)\simeq g(B)/g(R)$, so

$$
\#\operatorname{coker}(g f)=[C:g(B)]\,[B:R+K].
$$

The map $f$ sends $\ker(g f)$ onto $R\cap K$ with kernel $\ker f$, giving $\#\ker(g f)=\#\ker f\cdot\#(R\cap K)$. Together the two identities give the index of the composite. The product formulas also hold when infinite cardinalities are recorded as $0$. [Lean source · Decomposing the cokernel and kernel of the composite](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean&view=source&end=33#L26)

Put $d=[K:R\cap K]=[R+K:R]$. Then $[B:R]=[B:R+K]d$ and $\#K=\#(R\cap K)d$. If $q(f)\ne0$, the index $[B:R]$ is finite, so $d$ is finite. If $q(g)\ne0$, then $K$ is finite, again making $d$ finite. In either case $d$ is a positive integer. Substitute in $q(f)q(g)$ and cancel $d$ to obtain $q(g f)=q(f)q(g)$. If any remaining count is $0$, the product identities and the convention for division by zero give the same equality. [Lean source · Canceling the common relative index when either index is nonzero](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean&view=source&end=33#L27)

### L35 cokerKerIndex_mul_of_exact

Given a short exact sequence $0\to A\xrightarrow{f}B\xrightarrow{g}C\to0$, let $\ell$ denote integer multiplication on each group. Introduce the map

$$
\psi:B\oplus A\longrightarrow B\oplus C,\qquad
\psi(b,a)=(\ell b-f(a),g(b)).
$$

If $\psi(b,a)=0$, then $g(b)=0$, so write $b=f(a')$. Since $f$ is injective, $a=\ell a'$. Conversely every such pair maps to zero, so $\ker\psi$ is the image of $a'\mapsto(f(a'),\ell a')$. Also $\operatorname{im}\psi$ is the kernel of $(b,c)\mapsto-g(b)+\ell c$. Composing with this map gives zero. For the reverse inclusion, if $g(b)=\ell c$, choose $y$ with $g(y)=c$ by surjectivity, then $a$ with $f(a)=\ell y-b$ by exactness. This gives $\psi(y,a)=(b,c)$. [Lean source · Verifying the two exactness conditions for $\psi$](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean&view=source&end=41#L35)

Let $\alpha:B\to\operatorname{im}\psi$ send $b\mapsto\psi(b,0)$ and let $\beta:\operatorname{im}\psi\to B$ be projection on the first coordinate. Then $\beta\alpha=\ell_B$. The kernel description gives $\ker\alpha\simeq A[\ell]$ and $\operatorname{coker}\alpha\simeq (B\oplus A)/(B\oplus0+\ker\psi)\simeq A/\ell A$, so $q(\alpha)=q(\ell_A)$. The image description gives $\ker\beta$ equal to $\{0\}\oplus C[\ell]$ and $\operatorname{im}\beta=g^{-1}(\ell C)$. Hence $\operatorname{coker}\beta\simeq C/\ell C$ and $q(\beta)=q(\ell_C)$. When $q(\ell_A)\ne0$, the formula for a composite gives

$$
q(\ell_B)=q(\ell_A)q(\ell_C).
$$

[Lean source · Factoring multiplication by $\ell$ into two maps and computing their indices](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean&view=source&end=46#L42)

[Lean source](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean&view=source&end=46#L35)

### L50 cokerKerIndex_natCast_eq_of_ne_zero

If $q(f)\ne0$, use $f\circ\ell_A=\ell_B\circ f$ and apply multiplicativity to both composites. This gives $q(f)q(\ell_A)=q(\ell_B)q(f)$. Cancel the nonzero $q(f)$ to get $q(\ell_A)=q(\ell_B)$. [Lean source · Comparing the composites and canceling $q(f)$](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean&view=source&end=52#L48)

### L56 cokerKerIndex_eq_pow_finrank

Let $A$ be a finitely generated abelian group, $r=\operatorname{rank}_{\mathbb Z}A$, and $\ell>0$. The quotient map $A\to A/A_{\rm tors}$ has finite kernel and trivial cokernel. Thus the index $q(\ell_A)$ can be computed on the free quotient $A/A_{\rm tors}\simeq\mathbb Z^r$. On $\mathbb Z^r$, multiplication by $\ell$ has trivial kernel and cokernel $(\mathbb Z/\ell\mathbb Z)^r$. Therefore $q(\ell_A)=\ell^r\ne0$. [Lean source · Passing to the torsion-free quotient](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean&view=source&end=59#L54)

## Counting equivariant maps

### L64 card_hom_lattice_eq_card_equivariant

Let a finite group $\Delta$ act on a finite set $Z$ and on a finitely generated abelian group $C$. Let $B$ be a finite $\mathbb F_\ell$-vector space with $\Delta$-action $\sigma$. There is an additive homomorphism $\tau:B\to B$ with $\sum_{g\in\Delta}\sigma(g)\tau\sigma(g^{-1})=1$. Since $\ell$ is prime, $\tau$ is automatically $\mathbb F_\ell$-linear. We compare the number of equivariant homomorphisms killing the torsion of $C$ with the number of equivariant maps $Z\to B$. Write $L=C/C_{\rm tors}$. The first number is the cardinality of $\operatorname{Hom}_\Delta(L,B)$. [Lean source · The counting assertion and the torsion-free quotient](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean&view=source&end=75#L61)

**Counting equivariant homomorphisms with a projection.** For any free $\mathbb Z$-lattice $M$, write $\rho$ for its $\Delta$-action. On $\operatorname{Hom}_{\mathbb Z}(M,B)$ define

$$
P_M(F)=\sum_{g\in\Delta}\sigma(g)\tau F\rho(g^{-1}).
$$

Acting by a group element and reindexing the sum shows that $P_M(F)$ is equivariant. For equivariant $F$, the relation $F\rho(g^{-1})=\sigma(g^{-1})F$ and the defining condition on $\tau$ give $P_M(F)=F$. Thus $P_M$ is a projection, with $1$-eigenspace exactly $\operatorname{Hom}_\Delta(M,B)$. The projection splits into its $0,1$ eigenspaces. The multiplicity of the root $1$ in its characteristic polynomial is the dimension of the fixed space, whose cardinality is $\ell$ raised to that dimension. [Lean source · Identifying the equivariant maps with the 1-eigenspace of a projection](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean&view=source&end=85#L70)

**Comparing the projections on the two lattices.** Choose an $\mathbb F_\ell$-basis of $B$ and lift the entries of the matrices of $\sigma(g)\tau$ to integer matrices $N_g$. The matrix of $P_M$ is the reduction modulo $\ell$ of the integer matrix $\sum_g\rho(g^{-1})^{\mathsf T}\otimes N_g$. The real-linearly independent functionals $\Lambda_z$ in the hypothesis kill the torsion of $C$ and give a basis of the real dual of $L$, since $|Z|\le\operatorname{rank} L\le |Z|$. The identity $\Lambda_z\circ\rho(g^{-1})=\Lambda_{g z}$ shows that in this dual basis the action is the permutation representation. The integer matrices obtained from $M=L$ and $M=\mathbb Z[Z]$ thus become conjugate over the reals in the corresponding bases. Their integer characteristic polynomials agree. After reduction modulo $\ell$ the polynomials still agree, so both the multiplicity of the root $1$ and the cardinalities of the spaces of equivariant homomorphisms agree. For $\mathbb Z[Z]$, evaluation on the basis $Z$ gives a bijection between equivariant homomorphisms and equivariant maps $Z\to B$. [Lean source · Comparing the characteristic polynomials over the reals and reducing modulo $\ell$](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean&view=source&end=99#L86)

[Lean source](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean&view=source&end=99#L64)

## Tate's index formula

### L107 Tate.index_formula

Let $\ell$ be prime, $\sigma^\ell=1$, and $j:C\to B$ be injective. Suppose the sequence

$$
C\xrightarrow{j}B\xrightarrow{\sigma-1} B\xrightarrow{s}C
$$

is exact at both copies of $B$ and $s j=\ell_C$. Write $D=(\sigma-1)B=\ker s$, $t=(\sigma-1)|_D$, and $q_C=q(\ell_C)\ne0$. From $j(C)=\ker(\sigma-1)$ we obtain

$$
\ker t=D\cap j(C)\simeq C[\ell].
$$

Since $(\sigma-1):B\to D$ is surjective, $D/tD\simeq B/(j(C)+D)\simeq sB/\ell C$. The last isomorphism uses $s(D)=0$ and $s(j(C))=\ell C$. The finiteness of the kernel and cokernel of multiplication on the end group implies that both $[C:sB]$ and $q(t)$ are nonzero, and

$$
[C:sB]\,q(t)=q_C.
$$

[Lean source · Computing the kernel, cokernel, and relative index for $t$](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean&view=source&end=114#L104)

On $D$, the operator $1+\sigma+\cdots+\sigma^{\ell-1}$ vanishes because its product with $\sigma-1$ equals $\sigma^\ell-1$. Thus $\mathbb Z[\zeta_\ell]$ acts on $D$ by letting $\zeta_\ell$ act as $\sigma|_D$. In $\mathbb Z[\zeta_\ell]$, we have $\ell=\prod_{i=1}^{\ell-1}(1-\zeta_\ell^i)$, and each $1-\zeta_\ell^i$ is associated to $1-\zeta_\ell$. Indeed each divides the other by using $i$ in one direction and its inverse modulo $\ell$ in the other. Consequently $\ell$ is associated to $(\zeta_\ell-1)^{\ell-1}$. On $D$ this means multiplication by $\ell$ differs from $t^{\ell-1}$ by an automorphism, so

$$
q(\ell_D)=q(t^{\ell-1})=q(t)^{\ell-1}.
$$

The last identity follows by applying multiplicativity under composition repeatedly, since $q(t)\ne0$. [Lean source · Giving the range an action of the cyclotomic integer ring and computing multiplication by $\ell$ as a power of $t$](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean&view=source&end=122#L115)

The short exact sequence $0\to C\xrightarrow j B\xrightarrow{\sigma-1}D\to0$ gives $q(\ell_B)=q_Cq(\ell_D)=q_Cq(t)^{\ell-1}$ since $q_C\ne0$. Substituting the first step's relation $[C:sB]\,q(t)=q_C$ yields

$$
[C:sB]^{\ell-1}q(\ell_B)=q_C^\ell .
$$

[Lean source · Combining the exact-sequence index with the previous identities](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean&view=source&end=124#L123)

[Lean source](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean&view=source&end=124#L107)

## Extending a homomorphism that kills a prescribed subgroup

### L128 exists_monoidHom_extend

Let $A,G,C$ be abelian groups with $C$ divisible and $H\le G$, and let $f:A\to G$ and $\theta:A\to C$ be homomorphisms. Assume that $f(a)\in H$ implies $\theta(a)=1$. Let $q:G\to G/H$ be the quotient. If $q(f(a))=q(f(b))$, then $f(ab^{-1})\in H$, so $\theta(ab^{-1})=1$ and $\theta(a)=\theta(b)$. Hence $\bar\theta(q(f(a)))=\theta(a)$ defines a homomorphism on $\operatorname{im}(q\circ f)$. [Lean source · Expressing the assumption as a condition on the kernel of a composite](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean&view=source&end=131#L126)

Divisible abelian groups are injective objects in the category of $\mathbb Z$-modules, so $\bar\theta$ extends across $\operatorname{im}(q\circ f)\hookrightarrow G/H$ to $\Theta:G/H\to C$. Take $\chi=\Theta\circ q$. Then $H\subseteq\ker\chi$ and $\chi(f(a))=\bar\theta(q(f(a)))=\theta(a)$. In the formal proof `QZ.exists_extend` extends the homomorphism in additive notation, which is then converted back to multiplicative notation. [Lean source · Extending into a divisible group and pulling the result back](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean&view=source&end=131#L128)
