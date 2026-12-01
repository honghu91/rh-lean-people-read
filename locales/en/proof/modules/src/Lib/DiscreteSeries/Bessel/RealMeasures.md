# Haar coordinates and compact integration domains for the Bessel unipotent group

Write $\mathcal U$ for the real Bessel unipotent group, $\mathcal U^0$ for the subgroup fixing the frame, and $\mathcal S=\mathcal U\mathcal H$, where $\mathcal H$ acts on the definite middle block. We identify Haar measure on the unipotent groups with Lebesgue measure in the free matrix entries and construct the compact integration domain used in the open-cell estimate. [Explicit coordinates on the unipotent group](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean)

### L23 mem_besselU0_iff_apply

An element $u\in\mathcal U$ agrees with the identity at position $(i,j)$ whenever $\operatorname{lev}(j)\le\operatorname{lev}(i)$. Membership in $\mathcal U^0$ also requires fixing each frame column, so every such column agrees with the identity. Taking these conditions together gives the entrywise characterization. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=24#L23)

### L26 continuous_embedH

Using the fixed column matrix $W$, the compact-block inclusion has matrix $I-WW^*+WhW^*$. The matrix depends affinely on $h$, so the map into the group is continuous. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=27#L26)

### L31 IsUnimodularHaar

The condition requires $\nu$ to be a left Haar measure on the subgroup, also invariant under right translation and inversion, and $\sigma$-finite. It further requires a measurable cutoff weight with integral one along each orbit of the subgroup. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=32#L29)

### L36 exists_dilation

Let $o=\varrho$ and let $r$ be the size of the full matrix. For $T\ge1$ take the diagonal matrix $d$ with entry $T^{o-\operatorname{lev}(i)}$ at index $i$. The levels of a pair of hyperbolically paired basis vectors sum to $2o$, so their two entries multiply to one. On the middle level the exponent is zero. Thus $d$ preserves the Hermitian form and $\|d\|\le T^o$. The $(i,j)$ entry of $d^{-1}ud$ is $T^{\operatorname{lev}(i)-\operatorname{lev}(j)}u_{ij}$.

For $u\in\mathcal U$, any nonzero entry of $d^{-1}ud-I$ occurs where $\operatorname{lev}(j)>\operatorname{lev}(i)$. The scale factor is at most $1/T$, so each entry has modulus at most $\|u\|/T$. The entrywise operator-norm estimate gives $\|d^{-1}ud-I\|\le r^2\|u\|/T$ and hence $\|d^{-1}ud\|\le1+r^2\|u\|/T$. [Operator norm bounded by matrix entries](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean#l88-l2_opnorm_le_of_apply) · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=47#L34)

### L54 measurePreserving_conj_bessel

Suppose $S$ is defined by requiring specified matrix entries to agree with the identity and is normalized by $\mathcal S$. Thus $S$ is a closed subgroup. For an element $g$ normalizing $S$, the conjugation pushforward of Haar measure is a positive scalar $\chi(g)$ times the original measure $\mu$. Uniqueness of Haar measure makes $\chi$ multiplicative. Set $B=\{v\in S:\|v\|\le2\}$. This is compact and contains a neighborhood of the identity, so $0<\mu(B)<\infty$. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=63#L51)

For any $s\in\mathcal S$ write $s=u\iota(h)$ with $u\in\mathcal U$. Take $T=\|u\|\ge1$ and the $d$ from L36. Diagonal conjugation multiplies each off-diagonal entry by a nonzero scalar and fixes diagonal entries. Thus $d$ normalizes $S$, and $u'=d^{-1}ud$ has the same value of $\chi$ as $u$. We have $\|u'\|\le1+r^2$. Left multiplication by the Euclidean unitary matrix $\iota(h)$ preserves the norm. The Hermitian involution $J_1$ gives $g^{-1}=J_1g^*J_1$, so a group element and its inverse have the same operator norm. Therefore $s'=\iota(h)u'$ satisfies

$$
\chi(s')=\chi(s),\qquad \|s'\|=\|(s')^{-1}\|\le1+r^2 .
$$

The inverse image of $B$ under conjugation $v\mapsto s'v(s')^{-1}$ lies in $\{v\in S:\|v\|\le2(1+r^2)^2\}$. This norm ball is compact. Hence $\chi(s)\mu(B)$ has a finite upper bound independent of $s$. A positive multiplicative character bounded on the whole group is identically one. A value greater than one has unbounded positive integral powers, and a value smaller than one gives a value greater than one on the inverse element. Thus conjugation by $\mathcal S$ preserves $\mu$. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=73#L64)

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=73#L54)

### L75 exists_measurePreserving_freeEntries

Let $S$ be defined by the entry condition $P$. The free complex entries in row $a$ of the first block are those where $P(a,i)$ fails and $\operatorname{lev}(i)<2o-a$. Retain also the imaginary part at the position corresponding to the dual of that row. For fixed $g\in\mathcal U$, expand

$$
ug=u+g-I+(u-I)(g-I).
$$

In the final summand, at row $a$ and column $j$, an intermediate index $i$ can contribute only if $P(a,i)$ fails and $\operatorname{lev}(i)<\operatorname{lev}(j)$. When $j$ is a free complex position, all these $i$ are free positions of the same row at strictly lower levels. The complex coordinates thus undergo a triangular linear map with diagonal entries one, followed by a translation. Its real Jacobian is one. For $j=e_a^*$, the level is $2o-a$. The change in the imaginary part also depends only on those free complex entries, with the original imaginary part translated by a linear function of them and a constant. This translation preserves Lebesgue measure on each fiber. Together these maps give the required measure-preserving transformation. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=86#L75)

### L91 IsUnimodularHaar.of_freeEntries

Assume also $S\le\mathcal U$, normalized by $\mathcal S$, and suppose the free-entry map $f$ is injective and pushes $\nu$ forward to Lebesgue measure. The closed subgroup $S$ is locally compact and standard Borel. The measurable injection $f$ is therefore a measurable embedding, and $\nu$ is $\sigma$-finite. For $g\in S$, L75 gives $f(ug)=T_g(f(u))$ with $T_g$ preserving Lebesgue measure. Both $\nu$ and the right translate of $\nu$ have the same pushforward under $f$. The measurable embedding therefore makes the two measures equal. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=101#L91)

Choose a left Haar measure on $S$. By L54 it is invariant under conjugation by $S$. Right translation is conjugation followed by left translation, making the measure right Haar as well. By uniqueness of right-invariant measure, $\nu$ is a scalar multiple of it. Pull back a normalized Gaussian from the free coordinates. Its integral against $\nu$ is one, making the factor strictly positive and finite. Thus $\nu$ is bi-invariant Haar and inversion preserves it. The left action of the closed subgroup on $G_1$ is proper, since $(s,g)\mapsto(sg,g)$ is a closed embedding with image given by $xg^{-1}\in S$. Apply the cutoff existence lemma to obtain the required normalization on orbits. [Existence of a cutoff for a proper action](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FUnimodular.lean#l43-hascutoff_of_proper) · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=104#L94)

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=104#L91)

### L108 continuous_unipotentOf

The unipotent matrix is assembled from real-linear terms in $A,B$ and the quadratic term $AA^*$. Each matrix entry is continuous, hence so is the map into the group. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=109#L108)

### L111 continuous_liftUnitri

The lifting formula uses the upper-triangular coordinates, matrix multiplication, and the adjugate. The entries of the adjugate are polynomials, so the lift is continuous. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=112#L111)

### L121 besselHaar₀_spec

In parameters $(A,B)$ the free entries are all the entries of $A$, the strictly upper-triangular entries of $C=S(B)-AA^*/2$, and the imaginary parts of its diagonal. Passing from the real matrix $B$ to these independent coordinates of $S(B)$ is a measure-preserving real-linear isomorphism. For each off-diagonal pair, an orthogonal change with factor $1/\sqrt2$ sends the two real parameters to the real and imaginary parts of a complex entry. Each diagonal parameter gives its imaginary part directly. For fixed $A$, using $C$ only translates these coordinates. Thus the map from the parameters to the free entries is injective and preserves measure. The parametrization $U(A,B)$ covers $\mathcal U^0$, so the free entries determine the group element and push the coordinate measure $\nu_0$ forward to Lebesgue measure. [Real coordinates on skew-Hermitian matrices](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FUnitaryNorm.lean#l27-skewofreal) · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=143#L116)

### L145 isUnimodularHaar_besselHaar₀

By L23 the subgroup fixing the frame is defined by prescribed matrix entries. It lies in $\mathcal U$ and is normalized by $\mathcal S$. L121 gives an injective and measure-preserving free-entry map. Apply L91 to conclude that $\nu_0$ is bi-invariant Haar measure with a cutoff. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=147#L145)

### L151 injective_freeEntries_besselU

Suppose $u,v\in\mathcal U$ have the same free entries. Right multiply both by $v^{-1}$. By L75 the free entries of $uv^{-1}$ agree with those of the identity. They contain all strictly upper-triangular entries of the frame matrix, and the unipotent conditions prescribe the remaining frame entries. Thus $uv^{-1}$ fixes the frame. Its free entries in $\mathcal U^0$ agree with those of the identity. Injectivity from L121 gives $uv^{-1}=1$, so $u=v$. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=157#L149)

### L162 exists_tube

Let $\nu_0$ be Haar measure on $\mathcal U^0$ and take $T\ge8r$. We seek a subset $\Omega\subset\mathcal U^0$ of positive finite measure and a compact set $B\subset G_1$ with $\Omega\{z:\|z\|\le T\}\subset B$ and $\nu_0\{u:uy\in B\}\le T\nu_0(\Omega)$ for every $y$. Also require the norm on $B$ to be at most $T^{20(o+1)}$. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=165#L159)

**Choose a layer with controlled volume growth.** Apply L36 with $T^6$, put $j(u)=d^{-1}ud$, and set

$$
A_i=\{u\in\mathcal U^0:\|j(u)\|\le i+2\},\qquad M=10r^2.
$$

Since $M+2\le T^2$, the norm-ball covering formula applies with $D=1$, $R=M+2$, and $K=T^5$, because $3R^2\le3T^4\le T^5$. Also $\|j(u)-I\|\le1$ implies $u\in A_0$, so

$$
\nu_0(A_M)\le T^{5\cdot 2r^2}\nu_0(A_0)=T^M\nu_0(A_0).
$$

If the volume of every successive layer were more than $T$ times that of its predecessor, this inequality would fail. There is therefore $i<M$ with $\nu_0(A_{i+1})\le T\nu_0(A_i)$. Set $\Omega=A_i$. It is the inverse image of a compact norm ball under conjugation and restriction to a closed subgroup, so it is compact. It contains a neighborhood of the identity, giving $0<\nu_0(\Omega)<\infty$. [Finite covering bound for norm balls](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FRegularRepL2.lean#l39-measure_ball_le_covering) · [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=180#L166)

**Construct the compact domain and bound its intersection with each orbit.** Set $B=\Omega\{z:\|z\|\le T\}$. It is the image of a product of two compact sets. Since $\|d\|\le T^{6o}$ and $i+2\le T^2$, each $uz\in B$ satisfies

$$
\|uz\|\le \|d\|\,\|j(u)\|\,\|d^{-1}\|\,\|z\|
\le T^{12o+3}\le T^{20(o+1)}.
$$

Fix $y$. If its orbit fiber is nonempty, choose $u$ with $uy=sz$, where $s\in\Omega$ and $\|z\|\le T$. For any other point $v$ in the fiber write $vy=qw$ with $q\in\Omega$ and $\|w\|\le T$. Then

$$
q^{-1}vu^{-1}s=wz^{-1}\in\mathcal U^0,\qquad
\|wz^{-1}\|\le T^2.
$$

The dilation estimate makes the norm of this element under $j$ at most $1+r^2/T^4$. Thus

$$
\|j(vu^{-1}s)\|\le(i+2)(1+r^2/T^4)\le i+3.
$$

The last step uses $i+2\le T^2$ and $r\le T$. Consequently $v\in A_{i+1}s^{-1}u$, placing the entire fiber in one right translate. Right invariance of Haar measure bounds its measure by $\nu_0(A_{i+1})\le T\nu_0(\Omega)$. An empty fiber has measure zero. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=190#L179)

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=190#L162)

### L197 measurePreserving_freeEntries_besselHaar

Push forward the product of Lebesgue measure on the frame coordinates $x$ and the measure on the subgroup fixing the frame by $(x,u_0)\mapsto u_0\widetilde x$ to obtain the coordinate measure on $\mathcal U$. Since $u_0$ fixes the frame, the free entries on the frame recover $x$. The other free entries are the positions used for the subgroup fixing the frame. For fixed $x$, L75 gives a measure-preserving change from the free entries of $u_0$ to those entries of $u_0\widetilde x$. First use L121 on each fiber, then integrate over $x$ to obtain Lebesgue measure on all the free entries. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=207#L192)

### L209 Haar measure on the full Bessel unipotent group

The entrywise upper-triangular condition defines $\mathcal U$, and $\mathcal S$ normalizes it. L151 gives injectivity of the free-entry map and L197 shows it preserves measure. Apply L91 to obtain the chosen bi-invariant Haar measure and the orbit cutoff on $\mathcal U$. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=211#L209)

### L213 sigmaFinite_G₁

The group $G_1$ embeds as a closed subset of a finite-dimensional matrix space. Countably many increasing compact norm balls cover it. Haar measure is finite on each compact ball and is thus $\sigma$-finite. [Lean source](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean&view=source&end=214#L213)
