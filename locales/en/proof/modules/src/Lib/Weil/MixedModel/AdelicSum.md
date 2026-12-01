# Finite Schwartz–Bruhat functions and the adelic Heisenberg decomposition

Let $e_S$ be the coordinate idempotent in the finite adele ring, equal to $1$ on $S$ and $0$ elsewhere. Write $\mathcal O=\widehat{\mathcal O}_E$ and $K=\mathcal O^n$. [Definition of the finite integral box](#l28-integralbox "Starts at the first subsection for these definitions or lemmas")

### L28 integralBox

In the space of finite-adelic vectors, take the inverse image of the integral lattice $K$ by $x\mapsto e_Sx$. The resulting additive subgroup consists of vectors integral at every place in $S$. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=28#L27)

### L32 boxIndicator

Define $1_S(x)$ as the complex-valued indicator of the integral box, equal to $1$ there and $0$ elsewhere. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=32#L30)

### L38 IsSchwartzBruhat

A finite-adelic function $\Psi$ is Schwartz–Bruhat above $S$ if it depends only on $e_Sx$, is locally constant, and the projections to $S$ of all nonzero points lie in one compact set. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=41#L36)

### L45 detOn

For a finite-adelic invertible matrix $g$, retain its matrices on $S$ and use the identity at all other places. Take the determinant and embed it as the finite part of the full idèle $\det_Sg$. The construction is multiplicative. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=46#L43)

### L50 cosetIndicator

For a finite idèle $t$ and a center $z$, set $x\mapsto1_S(t^{-1}(x-z))$. It is the indicator of the integral-box coset with center $z$ and scale $t$. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=50#L48)

### L55 boxIndicator_apply

By definition, the indicator takes value $1$ at $x$ if $x$ lies in the integral box and $0$ if it lies outside. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=55#L54)

### L61 mem_integralBox

Membership of $x$ in the integral box means that $e_S x$ lies in the integral lattice. Coordinatewise, it means $e_S x_i\in\mathcal O$ for every $i$. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=61#L60)

### L64 isOpen_integralBox

The subgroup $K$ is open and $x\mapsto e_Sx$ is continuous. Thus the inverse image of $K$ under this map is the open subgroup defining the integral box. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=64#L63)

### L66 detOn_apply

At $w$, cutting down the matrix gives $g_w$ when $w\in S$ and the identity otherwise. Since local evaluation commutes with determinants, the respective values are $\det g_w$ and $1$. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=68#L66)

### L70 detOn_eq_prod

If $S$ is finite, embed the determinant at each $w\in S$ as an idèle with that component at $w$ and identity elsewhere. Their product agrees with $\det_Sg$ at every place. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=72#L70)

### L90 schrodingerAct

The finite Schrödinger action sends $\Psi$ to the function

$$
x\longmapsto
\psi_0\!\left(\tfrac12 y^* e_S(2x+y)\right)\Psi(x+y).
$$

At fixed $y$, translation and multiplication by a fixed character are linear in $\Psi$. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=91#L88)

### L95 schrodingerComb

For finitely supported coefficients $c_y$, apply each translation parameter $y$ to the box indicator, multiply by $c_y$, and take the finite sum. This is a linear map from the coefficient space to the function space. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=95#L93)

### L99 localInner

Define the local inner product by integrating $\overline\Psi\Psi'$ on finite-adelic vectors integral outside $S$. Normalize Haar measure to make $K$ have volume $1$. Thus the integral ranges over the full coordinates of $S$ and the integral coordinates elsewhere. [Lean source · Integrating over vectors integral off $S$](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=99#L97)

### L104 integralBox_compl_inter

Requiring $x$ to be integral both on $S$ and on its complement is equivalent to integrality at all finite places. Thus the intersection of the two integral boxes is $K$. [Lean source · Combining integrality on $S$ and its complement](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=105#L103)

### L107 isLocallyConstant_psi₀

The character $\psi_0$ is trivial on the open integral ring $\mathcal O$. By its additive character law, for fixed $x$ the value stays fixed under addition of any element of $\mathcal O$. Thus $\psi_0$ is locally constant. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=109#L107)

### L111 isSchwartzBruhat_boxIndicator

The box indicator depends only on the coordinates of $S$. The subgroup is open and closed, so the indicator is locally constant. At every nonzero value, $e_S x$ lies in the compact integral lattice $K$, as required for the projected support. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=113#L111)

### L117 IsSchwartzBruhat.comp

Suppose a matrix $A$ has left inverse $B$. Consider $x\mapsto\Psi(Ax+y)$. Because the matrix operations commute with $e_S$, the function depends only on $e_Sx$. Pullback by the continuous affine map preserves local constancy. At a nonzero value, $e_S(Ax+y)$ lies in a compact set $C$ containing the projected support of $\Psi$. Consequently $e_S x=B(e_S(Ax+y)-e_Sy)$ lies in the compact set $B(C-e_Sy)$, proving the support condition. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=119#L117)

### L121 IsSchwartzBruhat.comp_add

Set $A=B=1$ in the preceding result. Translation therefore preserves the three Schwartz–Bruhat conditions. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=122#L121)

### L124 IsSchwartzBruhat.comp_mulVec

Take $A=g,B=g^{-1}$ and zero translation. Pullback along an invertible matrix preserves the Schwartz–Bruhat conditions. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=125#L124)

### L130 IsSchwartzBruhat.eq_sum_cosetIndicator

Suppose $\Psi$ is constant on every scale-$t$ integral-box coset containing a point of nonzero value. The scaled integral box is an open additive subgroup, so its quotient is discrete. Since $\Psi$ depends only on the coordinates of $S$, each nonzero coset has a representative in the compact set containing the projected support. The image of this compact set in the discrete quotient is finite. Choose a representative $q$ for each nonzero coset and use coefficient $\Psi(q)$. The cosets are disjoint, so at most one indicator is nonzero at any given point. Constancy on the cosets gives

$$
\Psi(x)=\sum_q\Psi(q)\,1_S(t^{-1}(x-q)).
$$

[Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=141#L127)

### L143 IsSchwartzBruhat.integrableOn

Let $F$ be continuous and let $\Psi$ be a local Schwartz–Bruhat function. In the region integral outside $S$, each point where $F(x)\Psi(x)$ is nonzero satisfies two conditions. Its projection $e_Sx$ lies in the compact set $C$ containing the projected support of $\Psi$, and $(1-e_S)x$ lies in the integral lattice $K$. Thus the nonzero points of the product lie in the compact set $C+K$. The product is continuous, hence integrable there and on the prescribed region. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=146#L143)

### L151 IsSchwartzBruhat.mem_of_cosets

Let $P$ be a complex linear subspace with the following property. At each point with $\Psi(y)\ne0$, there is a neighborhood such that any coset of integral idèle scale whose projection to $S$ lies in the neighborhood has its indicator in $P$. Choose locally constant neighborhoods everywhere, intersecting them with these chosen neighborhoods at the nonzero points. The Lebesgue number lemma on the compact set containing the projected support gives a common neighborhood of zero. Adding it to any point of the compact set stays within one of the locally constant neighborhoods.

Choose a positive integer $N$ with $N K$ contained in that neighborhood of zero. The integer $N$ gives an idèle integral at every finite place. The projections to $S$ of the scale-$N$ coset of any nonzero point lie inside the corresponding neighborhood, so $\Psi$ is constant on the whole coset. In the finite coset decomposition each occurring indicator belongs to $P$ by the local condition. Their linear combination $\Psi$ lies in $P$ as well. [An adelic neighborhood of zero contains an integral multiple of the lattice](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l95-mem_nhds_zero_finadele_iff) · [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=163#L148)

### L167 Schwartz–Bruhat property of the coset indicator

A coset indicator comes from the integral-box indicator by translation and pullback along an invertible scalar matrix. Both operations preserve the Schwartz–Bruhat conditions. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=168#L167)

### L174 idem_mul_star

If $S$ and $\bar S$ are disjoint, at most one of $e_S,\overline{e_S}$ equals $1$ at each finite place. Their product is zero everywhere. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source#L174)

### L176 idem_conjClosure_eq_add_star

When $S$ and $\bar S$ are disjoint, the indicator of their union is the sum of their indicators. Hence $e_{S\cup\bar S}=e_S+\overline{e_S}$. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source#L176)

### L182 schrodingerAct_schrodingerAct

Assume $S\cap\bar S=\varnothing$. Expand the two Schrödinger operators pointwise. The function is evaluated at $x+y+y'$. Subtracting the character argument for the single action by $y+y'$ from that for the two actions leaves $\tfrac12((y')^*e_S y-y^*e_S y')$. The conjugation law for the finite character lets us replace $-y^*e_S y'$ by $(y')^*\overline{e_S}y$. Since $e_S\overline{e_S}=0$ and $e_{S\cup\bar S}=e_S+\overline{e_S}$, the two actions give

$$
\beta_f(e_{S\cup\bar S}y,e_{S\cup\bar S}y')
\operatorname{SchAct}(y+y')\Psi .
$$

This is the same composition factor as for the finite Heisenberg action. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=186#L182)

### L188 schrodingerAct_boxIndicator

Assume $S\cap\bar S=\varnothing$ and that $y$ is integral on $S\cup\bar S$. Then $x+y$ is integral on $S$ exactly when $x$ is integral on $S$, so translation preserves the box indicator. For $x$ in the box put $q=y^*e_Sy$ and $u=y^*e_Sx$, both integral. Let $\tau$ be the integral trace-one element, so $\tau+\bar\tau=1$. The self-pairing on $e_{S\cup\bar S}$ is $q+\bar q$. Multiplication by $\operatorname{semichar}(e_{S\cup\bar S}y)$ gives total character argument $u+\tau q+\tfrac12(\bar\tau q+\tau\bar q)$. The first two terms are integral, and the last is the sum of an element and its conjugate. Both give the trivial value under $\psi_0$. Thus the character is $1$ in the box, and the indicator vanishes outside it. The normalized translation fixes the box indicator. [The finite character is trivial on integral terms and conjugate sums](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean#l66-psi%E2%82%80_congr) · [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=194#L188)

### L200 IsSchwartzBruhat.schrodingerAct_idem

Assume $S\cap\bar S=\varnothing$. For a translation supported on $S$, the conjugate parameter is supported on $\bar S$ and its product with the $S$ part of the character argument is zero. The character is therefore $1$. Since $\Psi$ depends only on the coordinates of $S$, we have $\Psi(x+e_Sy)=\Psi(x+y)$. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=202#L198)

### L207 IsSchwartzBruhat.schrodingerAct_star

Assume $S\cap\bar S=\varnothing$. A translation supported on $\bar S$ leaves the $S$ input to $\Psi$ fixed, and the self-pairing of the translation in the character argument is zero. The result is $\psi_0(y^*e_Sx)\Psi(x)$, multiplication by the indicated additive character. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=210#L204)

### L212 The Schrödinger action preserves the Schwartz–Bruhat property

Translation preserves the Schwartz–Bruhat conditions. The character factor is locally constant and depends only on the projection to $S$, so the product stays locally constant and depends only on $S$. The translated function's projected support still bounds the nonzero points of the product. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=213#L212)

### L218 Space.exists_schrodingerComb_eq

Assume $S\cap\bar S=\varnothing$. The coset criterion reduces the claim to showing that every coset indicator of integral scale $t$ lies in the span of Schrödinger translates of the standard box indicator. First use center zero. If $x$ lies outside the integral box on $S$, then so does $t^{-1}x$ since $t$ is integral. Thus we may multiply by $1_S(x)$.

For $x$ in the box, put $a=t^{-1}e_Sx$. Self-duality of the standard lattice gives $1_S(t^{-1}x)=\int_K\psi_0(a^*q)\,dq$. Since $e_Sx$ is integral, the character is invariant under translation by $\bar t K$. The group $\bar tK$ is a compact open subgroup of $K$ of finite index. The integral is the equally weighted sum over $K/\bar t K$. The conjugation law for the character expresses each $\psi_0(a^*q)1_S(x)$ as modulation by the translation parameter $-\overline{e_S}\bar t^{-1}q$ on $\bar S$. Hence the indicator at center zero belongs to the span.

Finally act by translation by $-z$ in the coordinates of $S$ to obtain the coset indicator with center $z$. The Schrödinger composition law writes each resulting translated modulation as one action times a scalar. Thus all the coset indicators belong to the span, and the subspace criterion proves the claim for all such functions. [Character integral over the self-dual lattice](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean#l62-stdlatticemem_stdlattice_iff_psi%E2%82%80 "Starts at the first subsection for these definitions or lemmas") · [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=230#L215)

### L239 WeilData.conj_scaleIdele_mul

At an infinite place $v$ the normalizing scale is the positive number $(2\pi\Im\Phi_v(j))^{-1/2}$. The argument of the square root is strictly positive. Multiplying the scale by its conjugate and by $2\pi\Im\Phi_v(j)$ therefore gives $1$. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=241#L239)

### L250 realSigns

At a pair $(v,i)$ of an infinite place and a vector coordinate, assign the sign $s_i$. Thus every infinite place uses the same coordinate signs. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=250#L248)

### L254 adelicSum

Write $\kappa$ for the normalizing scale idèle. Combine real Fock coordinates $y$ and finite coordinates $z$, then multiply each coordinate by $\kappa$ to obtain an additive isomorphism to the adelic vectors. The inverse multiplies by $\kappa^{-1}$ and then takes the infinite and finite components separately.

Substitute this isomorphism into the adelic Heisenberg character. At each infinite place $\bar\kappa_v\kappa_v$ cancels $2\pi\Im\Phi_v(j)$ and leaves the standard real character with the prescribed signs. The finite scale yields the finite character in the definition of $\psi_0$. Thus the full character is the product of the real and finite characters. The same substitution in the vacuum makes the Gaussian the standard real vacuum and the integral-lattice indicator and phase the finite vacuum. This gives the Heisenberg orthogonal sum with vacuum. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=263#L252)

### L267 mat_mulVec_adelicSum

Adelic matrix multiplication is componentwise and commutes with the scalar $\kappa$. It acts by a block matrix over the infinite places in real coordinates and by the finite matrix on the finite coordinates. Applying these two actions and then combining by the isomorphism gives the full matrix action. [Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean&view=source&end=269#L267)
