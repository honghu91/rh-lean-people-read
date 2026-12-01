# Congruence levels and trivial stabilizers for definite unitary groups

Let $E$ be a CM field, $x$ a finite adelic matrix, and $\beta$ a matrix over $E$. A frame for $\beta$ is an invertible $x$ satisfying $x^*\beta x=\varepsilon I$ for some $\varepsilon\in\widehat{\mathbb Z}^\times$. A signed frame additionally requires $\Phi_w(\beta)$ to be positive definite at every infinite place $w\ne v_0$, and $\Phi_{v_0}(\beta)J$ to be positive definite at the distinguished place $v_0$. Here $J$ is the specified complex matrix. [Definition of a finite frame](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean#l35-isframefor "Starts at the first subsection for these definitions or lemmas") · [Positivity conditions at the infinite places](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean#l86-issignedframefor "Starts at the first subsection for these definitions or lemmas")

Expanding the Gram matrix gives the relation between the forms framed by a finite adelic matrix and by its product with another matrix. [Change of frame in the finite adeles](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FFrames.lean#l43-isframeformul_iff)

## Split places and the action on marked triples

### L26 IsSplitPrimeToDisc

This condition asks for some $b\in\mathbb Z$ such that $x=c_0(d)-b=(1+\sqrt{-d})/2-b$ lies in the prime ideal of the finite place $u$, and $x,\bar x$ are relatively prime. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=27#L26)

### L31 IsSplitPrimeToDisc.star_ne_and_prime_norm

Suppose that in the quadratic field, $x=c_0-b\in w$ and $x,\bar x$ are relatively prime. If $w=\bar w$, then $w$ contains $\bar x$ as well, which is impossible for a proper ideal containing two relatively prime elements. Thus $w\ne\bar w$. Let $p$ be the rational prime below them. There are already two distinct primes over $p$, so the ramification and residue degree formula in degree two forces both residue degrees to be one. The residue fields each have size $p$, and these two places exhaust the places above it. [Decomposition of primes in a quadratic field](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean#l108-quadfieldprime_inert_or_eq_mul) · [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=34#L24)

### L38 HasQuadSubfield

The type class records $d\equiv3\bmod 4$ and gives $E$ the structure of an algebra over $\mathbb Q(\sqrt{-d})$. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=39#L38)

### L43 SplitFinPlace

A split finite place consists of a finite place $w$ and evidence that $w$ differs from its conjugate. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source#L43)

### L53 numberedRoots

Choose classically among injections $n\hookrightarrow\mathbb C$ whose image, counted with multiplicities over the full index set, equals the root multiset of $(P.map\,t)$. Injections exist because $n$ is finite and $\mathbb C$ is infinite. When the root condition is attainable, choose one that satisfies it. Otherwise use any injection. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=54#L53)

### L58 eigenReflection

When $\varepsilon$ holds, form the Lagrange interpolating polynomial on the chosen list of roots of the characteristic polynomial under $\Phi(v_0)$, with value $1$ at the $i$th node and $-1$ at all other nodes. Evaluate this polynomial at $\Phi(v_0)(y)$. When $\varepsilon$ fails, evaluate the constant polynomial $1$, giving the identity matrix. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=59#L58)

### L68 MarkedTriple

A marked triple $(xK,y,z)$ consists of a coset of $K$ in the finite adelic general linear group, an element of $\mathrm{GL}_n(E)$, and a mark in a type $Z$, with default $Z=\mathbb C$. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source#L68)

### L70 Action of rational matrices on marked triples

For $\gamma\in\mathrm{GL}_n(E)$, left multiply the coset by its finite adelic image, conjugate the second entry by $\gamma$, and keep the mark fixed. This sends $(xK,y,z)$ to $(\gamma xK,\gamma y\gamma^{-1},z)$. Each entry carries a group action, so their product does too. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=71#L66)

### L75 γ

Embed $y^{-1}$ diagonally in the finite adelic general linear group and conjugate using $x$ to form $x^{-1}y^{-1}x$. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source#L75)

### L79 conjAtSplit

Take the inverse transpose of the local matrix and embed it in the finite adelic unitary group using `atSplit`. View the result as an adelic matrix. Its component at $v$ is $g^{-T}$, its component at $\bar v$ is the entrywise conjugate of $g$, and all other components are $1$. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=80#L79)

### L84 dualComponent

Take the component at $v$ and apply the inverse of the inverse-transpose automorphism. Composing with the map in L79 therefore gives back the original local matrix. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source#L84)

### L90 IsCuspidalType

For every idempotent matrix $\epsilon$ other than $0,1$, there must be $j\in J$ and a matrix $Y$ such that $j=1+\epsilon Y(1-\epsilon)$ and $\chi(j)\ne 1$. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=91#L90)

### L100 unifNorm

Take the finite idèle given by the chosen uniformizer at $v$ and by $1$ elsewhere, and apply the adelic norm for $E/\mathbb Q(\sqrt{-d_0})$. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source#L100)

### L104 centralScalar

Embed the finite idèle of the quadratic subfield into the finite idèles of $E$, conjugate it, and use the resulting unit as the entry of a scalar matrix. Each operation preserves multiplication and the identity. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=105#L104)

### L111 IsSafe

Write $u$ for the place in the quadratic subfield below $w$. Require that $u$ satisfy L26 and that the level $\mathfrak N$ lie outside the prime ideal of $w$. For every finite place $v$ above $\bar u$, also require that $\mathfrak N$ lie outside the prime ideal of $v$. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=112#L111)

### L121 SafePlace

Take the split finite places that also satisfy L111. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source#L121)

### L125 heckeIsogeny

Set $r=\dim_{k_v}U$. Apply `conjAtSplit` to the transpose of the standard coset representative of $U$. Left multiply the result by the inverse of the scalar matrix attached to the conjugate of $\operatorname{unifNorm}(v)^r$. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=126#L125)

### L138 levelGU

Intersect the adelic unitary similitude group with the principal congruence subgroup modulo $\mathfrak N\widehat{\mathcal O}_E$. A matrix must satisfy both conditions to lie in this level group. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source#L138)

### L142 heckeSum

Sum the adelic matrices from L125, taken as basis elements of the group algebra, over all $j$-dimensional subspaces $U$ of the residue-field vector space. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=143#L142)

### L147 heckeAlgebra

Take the submodule spanned by basis elements supported on the submonoid $\mathrm{GU}^+(E)$ of finite adelic unitary similitudes with integral inverse, and intersect it with the submodule `fixedToEigen`. With equal left and right levels and the trivial character, the condition is that the group-algebra element send $K$-fixed vectors to $K$-fixed vectors in each representation. In the coset representation this gives a left $K$-invariant coset function. The basis element of the group identity satisfies both conditions. The support condition is closed under multiplication by `spanOn.mul`, and compositions of operators preserving fixed vectors still preserve them. Hence the intersection is a subalgebra. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=149#L147)

### L157 heckeCosetFn

The map `cosetFn` sends the underlying group-algebra element $\sum_g a_g[g]$ to the coset function $\sum_g a_g\mathbf 1_{gK}$ for the level $K$. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=158#L157)

### L163 countTerm

Choose a triple $(q,y,i)$ in the orbit and an $x$ in the coset $q$. If $x$ satisfies `IsSignedFrame` for the specified eigenreflection, take the value of the coset function of $f$ at $x^{-1}y^{-1}xK$ times $\omega(P_y,i)$, where $P_y$ is the characteristic polynomial of $y$. Otherwise the term is $0$. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=166#L163)

### L170 IsRegularHecke

For every $y\in\mathrm{GL}_n(E)$ and every invertible finite adelic matrix $x$, a nonzero value of the coset function at $x^{-1}y^{-1}xK$ must imply that the characteristic polynomial of $y$ is separable. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=172#L170)

### L176 IsLieRoot

If the embedding $t$ lies over the distinguished infinite place $v_0$, the condition is $r=\mu$ for $t=\Phi(v_0)$ and $r\ne\bar\mu$ for its other embedding. If $t$ lies over a different infinite place, the condition requires that $t$ be the chosen embedding at that place. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=177#L176)

### L181 lieRoots

Replace each root $r$ of $(\sigma P)$ by the polynomial $rX$ if L176 holds and by the constant polynomial $r$ otherwise. Mapping the multiset preserves multiplicities. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source#L181)

### L185 localTerm

Write $\mu$ for the $j$th listed root. The $j$th Lagrange basis polynomial at $\mu X$ is the product of the factors $(r-\mu X)/(r-\mu)$ over all other listed roots $r$. Multiply it by $1-\sigma(\alpha_i)\eta$ for every $i,\sigma$ and each occurrence of $\eta$ in the multiset from L181. This gives the local term. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=186#L185)

### L198 More than one infinite place

The StablyUnram hypothesis supplies a primitive $5040$th root of unity in $E$, so $[E:\mathbb Q]\ge\varphi(5040)>2$. Since $E$ is totally imaginary, its degree is twice the number of infinite places. There are therefore at least two infinite places. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=200#L198)

## Determining a Hermitian form from its frame

### L204 mem_GU

Suppose $x^*x=aI$ for a finite idèle $a$ of the rationals. The class number of $\mathbb Q$ is $1$, so write $a$ as a principal finite idèle $s_f$ times a unit $u$ in $\widehat{\mathbb Z}^\times$. The modulus of the local units is $1$, so the finite idèle modulus is $c=|s|^{-1}>0$. Thus $c a=\operatorname{sgn}(s)\,u$ is still an integral unit. It follows that $x^*(cI)x$ is an integral unit times $I$, so $x$ is a frame for the scalar form $cI$. The original Gram equation already gives the similitude condition. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=212#L202)

### L214 mem_GUPlus_of_mem_levelGU

A member of the principal congruence level is a unitary similitude. The congruence condition also makes it invertible in the integral matrix ring, so its inverse is integral. These are the conditions defining $GU^+$. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=215#L214)

### L217 IsFrameFor.isHermitian_map

If $x^*\beta x=\varepsilon I$, then the right side, given by a rational finite integral unit, is fixed by conjugate transpose. Apply conjugate transpose to the left side and cancel the invertible matrices $x$ and $x^*$. This gives $\beta^*=\beta$ in the finite adeles. The diagonal embedding is injective, so the identity holds over $E$. Every complex embedding respects CM conjugation, so the image matrix is Hermitian. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=220#L217)

### L229 isSignedFrameFor_one

A finite adelic unitary matrix $g$ satisfies $g^*g=I$, so it frames the identity form with $\varepsilon=1$. At the infinite places take $J=I$, so all the matrices whose positivity is required are $I$. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=230#L228)

### L232 IsFrameFor.exists_intCast_eq

For $x\in GU^+$, all entries of $x^{-1}$ are integral. Rewrite $x^*(cI)x=\varepsilon I$ as $cI=\varepsilon(x^{-1})^*x^{-1}$. The right side has integral entries, and any diagonal entry shows that $c$ is integral at every finite place. As $c\in\mathbb Q$, this shows that $c$ is an integer. The matrix index set is nonempty, so there is a diagonal entry to use. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=235#L232)

### L237 IsScalarFrame.eq_one_of_mem_levelGU

If $x$ belongs to the principal congruence level, then $x$ and $x^{-1}$ lie in $GU^+$. If $x^{-1}$ frames $cI$, the preceding lemma gives $c\in\mathbb Z$. Invert $c(x^{-1})^*x^{-1}=\varepsilon I$ and conjugate the result by multiplying by $x^{-1}$ on the left and $x$ on the right to obtain $c^{-1}x^*x=\varepsilon^{-1}I$. Hence $x$ frames $c^{-1}I$, so $c^{-1}$ is also an integer. Positivity $c>0$ gives $c=1$. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=242#L237)

### L244 levelGU.isScalarFrame_inv_one

The principal congruence level is a subgroup, so $x^{-1}$ also belongs to it. Its membership in the similitude group supplies a frame for a positive scalar $c$, and the preceding lemma shows that $c$ is $1$. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=245#L244)

### L249 IsFrameFor.unique

Suppose $x$ frames both $\beta,\beta'$, with $x^*\beta x=\varepsilon I$ and $x^*\beta'x=\delta I$. Cancel the frame matrices to get $\beta'=\lambda\beta$ in the finite adeles, where $\lambda=\delta/\varepsilon\in\widehat{\mathbb Z}^\times$. Taking traces gives $\operatorname{tr}\beta'=\lambda\operatorname{tr}\beta$. At the given infinite place, $\beta$ is positive definite, so its trace is nonzero. Choose a nonzero coordinate of $\operatorname{tr}\beta$ in a $\mathbb Q$-basis. In the induced adelic coordinates the same equality holds in $\mathbb A_f(\mathbb Q)$, showing that $\lambda$ is the ratio of two rational coordinates and lies in $\mathbb Q^\times$. Since also $\lambda\in\widehat{\mathbb Z}^\times$, we have $\lambda=\pm1$. Both matrices are positive definite at the same place, so the scalar is positive. Thus $\lambda=1$ and $\beta'=\beta$. [Adelic coordinates from a field basis](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean#l127-ishomeomorph_adelecombination) · [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=260#L247)

### L265 IsSignedFrameFor.conj_eq_smul

Put $q=x'^{-1}yx$ and suppose that $q^{-1}$ frames $cI$. Right multiplication of $x$ by this inverse makes $xq^{-1}$ a frame for $c\beta$. On the other hand $yxq^{-1}=x'$, so it also frames $y^*\beta'y$. Choose an infinite place other than $v_0$. There $\beta,\beta'$ are positive definite, and $c>0$ and the invertibility of $y$ imply positivity for both new forms. Uniqueness of the form framed by this matrix gives $y^*\beta'y=c\beta$. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=270#L262)

### L275 IsSignedFrameFor.similitude_and_root_norm

Use the preceding result with $\beta'=\beta$ and $x'=x$ to get $y^*\beta y=c\beta$. At every infinite place $w$ take the positive definite matrix $B_w=\Phi_w(\beta)$, except at $w=v_0$ where we take $B_{v_0}=\Phi_{v_0}(\beta)J$. The given preservation of $J$ means that the matrix of $y$ commutes with $J$ there. At every place we therefore have $Y_w^*B_wY_w=cB_w$, with $Y_w=\Phi_w(y)$. For a nonzero eigenvector $u$ with $Y_wu=\lambda u$ this yields

$$
|\lambda|^2 u^*B_wu=c\,u^*B_wu .
$$

Since $u^*B_wu>0$, cancel it to obtain $|\lambda|^2=c$ for every eigenvalue at every infinite place. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=284#L272)

## Excluding stabilizers using traces and norms

### L289 IsSignedFrameFor.eq_one_of_congr_large_norm

Suppose $y$ preserves $J$ and its finite conjugate $x^{-1}yx$ is integral and congruent to the identity modulo an ideal $J_f$ of the finite integral adeles. Assume its inverse frames the scalar form $I$ and that $J_f\cap\mathcal O_E\subseteq I$. We prove that $y=1$ when $N(I)>(2n)^{[E:\mathbb Q]}$.

Set $a=\operatorname{tr}(y-I_n)$. The trace is invariant under conjugation, and the entries of $x^{-1}yx-I_n$ lie in $J_f$. Hence the finite adelic image of $a$ lies in $J_f$. It is therefore integral, and contraction gives $a\in I$. By the preceding lemma with scalar $1$, the eigenvalues of $y$ at every complex embedding lie on the unit circle. The trace is their sum, so $|\sigma(a)|\le2n$ at every embedding. Consequently

$$
|N_{E/\mathbb Q}(a)|\le(2n)^{[E:\mathbb Q]}<N(I).
$$

If $a\ne0$, membership $a\in I$ makes $|N(a)|$ a positive integer divisible by $N(I)$, contradicting the strict bound. Thus $\operatorname{tr}(y)=n$. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=302#L286)

Choose $w\ne v_0$ and put $B=\Phi_w(\beta)$ and $Y=\Phi_w(y)$. The form $B$ is positive definite and $Y^*BY=B$. Hence

$$
\begin{aligned}
\|B^{1/2}(Y-I)B^{-1/2}\|_{\rm HS}^2
&=\operatorname{tr}\!\left(B^{-1}(Y-I)^*B(Y-I)\right)\\
&=2n-2\operatorname{Re}\operatorname{tr}(Y)=0.
\end{aligned}
$$

It follows that $Y=I$ and, by injectivity of the embedding, $y=1$. In Lean, the same vanishing of the squared norm is expressed using a positive definite Kronecker product. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=306#L303)

[Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=306#L289)

### L311 IsNeat

Require $\mathfrak N\ne0$. In addition, for any signed frame $(x,\ell)$ and $y\in\mathrm{GL}_n(E)$, if $x^{-1}yx$ belongs to the finite adelic principal level $K(\mathfrak N)$ and the conjugation by $y$ at the distinguished embedding fixes $\ell$, then $y=1$. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=312#L311)

### L316 eventually_isNeat

Only finitely many finite places have bounded absolute norm. Thus outside a finite set, choose $w$ with $Nw>(2n)^{[E:\mathbb Q]}$. For a nonzero $\mathfrak n\in w$, the principal ideal $I=(\mathfrak n)$ is contained in the prime ideal of $w$, so $N(I)\ge Nw$. The principal congruence level modulo $\mathfrak n$ gives $J_f=\mathfrak n\widehat{\mathcal O}_E$, with contraction $(\mathfrak n)$ to the global integers. Indeed, $a/\mathfrak n$ is a global integer exactly when it is integral at every finite place. The inverse of the conjugated matrix frames the identity scalar form by the level result. The trace criterion now forces every rational stabilizer preserving $J$ at this level to be the identity. Thus each such nonzero $\mathfrak n$ is a neat level. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=320#L308)

### L328 classAut_eq_bot

In the standard definite unitary space take $\beta=I$ and $J=I$. Every finite adelic unitary matrix $g$ gives a signed frame. If a rational unitary matrix $y$ fixes $gK$, then $g^{-1}yg\in K$. Its inverse frames the identity form, and its reductions are identities at each specified $w_i$. The congruence ideal therefore contracts to $\bigcap_i w_i$ in $\mathcal O_E$. The distinct $w_i$ are pairwise relatively prime, so this intersection equals $I=\prod_i w_i$ and has norm $N(I)=\prod_i q_{w_i}$. The assumed strict norm bound lets us apply the trace criterion, giving $y=1$. This proves that all stabilizers are trivial. In rank zero the matrix group is already trivial. [Lean source](/?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean&view=source&end=338#L324)
