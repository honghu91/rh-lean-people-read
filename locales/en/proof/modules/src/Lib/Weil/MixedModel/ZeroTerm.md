# From hyperbolic splittings to the mixed Schrödinger model

Let $V=(J,X)$ be a Hermitian space over a CM field equipped with Weil data, with standard adelic form $\varepsilon=X^*JX$. Unless rational coordinates are specified, the frames $l,k,\iota$ are in standard adelic coordinates, and $l^\flat,k^\flat,\iota^\flat$ denote their coordinate projections. [The splitting and its adelic coordinates](#l58-spacesplitting "Starts at the first subsection for these definitions or lemmas")

Adapted frames use the standard hyperbolic frame. The finite slices are computed by Fourier integration over full boxes. [Mathematical proof · Explicit construction of the hyperbolic frame](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FHyperbolicSpace.lean#l23-hypspace) · [Mathematical proof · Fourier integration over translated boxes](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean#l54-spacefourier_boxindicator)

A covering multiplicity for compact boxes gives a uniform bound for the sum of the mixed coefficients. [Mathematical proof · Wiener-type bound for the sum](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean#l37-heisenbergisvacuumwiener_bound)

## Splitting coordinates and parabolic subgroups

### L32 G.mat_preserves_stdForm

By definition, the matrix of a unitary group element $g$ satisfies $g^*\varepsilon g=\varepsilon$. [Lean source · The form-preserving condition](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source#L32)

### L35 stdForm_mul_stdForm_mul

The standard form has diagonal entries $\pm1$ at the infinite places and is the identity matrix on the finite adèles, so $\varepsilon^2=1$. It follows that $\varepsilon(\varepsilon A)=A$. [Lean source · The square of the standard form](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=36#L34)

### L38 G.mat_inv

Multiplying $g^*\varepsilon g=\varepsilon$ on the left by $\varepsilon$ gives $(\varepsilon g^*\varepsilon)g=1$, hence $g^{-1}=\varepsilon g^*\varepsilon$. [Lean source · Inversion from the form-preserving identity](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source#L38)

### L45 Space.ratMap_mulVec_vecAtPoint

Let $i$ be a rational map from $V_1$ to $V$. Its matrix in standard coordinates is $X^{-1}iX_1$, and the coordinates of $y$ are $X_1^{-1}y$. Multiplication cancels $X_1$ and gives the coordinates of $iy$ as $X^{-1}iy$. [Lean source · Compatibility of the coordinate change with matrix action](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=46#L45)

### L48 Space.gram_at_point_eq_map

Take rational matrices $A,B$ and express their columns in standard coordinates. Use $\varepsilon=X^*JX$ to obtain the Gram identity

$$
(X^{-1}A)^*\varepsilon(X^{-1}B)=A^*JB,
$$

The matrix on the right is embedded entrywise into the adèles. [Lean source · Cancellation using the Gram identity of the frame](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=50#L48)

[Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=52#L48)

### L58 Space.Splitting

A splitting consists of two rational totally isotropic frames $k,l$ and an embedding $\iota$ of the residual space. The conditions are $l^*Jk=1$ and $\iota^*J\iota=J_0$, with $\iota$ orthogonal to both frames. The dimension condition $\dim V=\dim V_0+2p$ ensures that the three column blocks give a hyperbolic splitting of the whole space. [Lean source · Gram and rank conditions for a splitting](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=66#L56)

### L70 hypSum

Take the orthogonal direct sum of the standard hyperbolic space of rank $2p$ and the given space $V_0$. This is a model with $p$ hyperbolic planes and residual space $V_0$. [Lean source · Orthogonal sum with the standard hyperbolic space](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=70#L68)

### L77 splittingOfGram

Suppose $M$ is a matrix such that $M^*JM$ is the Gram matrix of the orthogonal sum of $p$ hyperbolic planes and $V_0$, and the total number of columns is $\dim V$. Read the three column blocks of $M$ in order as $l,k,\iota$. The corresponding blocks of the Gram matrix give the equations defining the splitting. [Lean source · Extracting the frame identities from the block Gram matrix](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=79#L75)

### L85 Space.Splitting.kAdelic

Embed the rational entries of $k$ into the adèles and multiply on the left by $X^{-1}$. This gives the frame $k$ in standard coordinates. [Lean source · Changing coordinates with the inverse frame](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=85#L83)

### L89 Space.Splitting.lAdelic

Embed the rational entries of $l$ into the adèles and multiply on the left by $X^{-1}$ to obtain the dual frame in standard coordinates. [Lean source · The coordinate change for $l$](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=89#L87)

### L93 Space.Splitting.iAdelic

The residual space has its own adelic frame $X_0$, so the embedding in standard coordinates is $X^{-1}\iota X_0$. [Lean source · Expressing the residual embedding in both frames](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=93#L91)

### L99 Space.Splitting.gram_kl

Take the conjugate transpose of $l^*Jk=1$ and use $J=J^*$ to obtain $k^*Jl=1$. [Lean source · Taking the adjoint of the hyperbolic cross block](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source#L99)

### L101 Space.Splitting.gram_ki

Taking the conjugate transpose of $\iota^*Jk=0$ gives $k^*J\iota=0$. [Lean source · Reversing the orthogonality pairing with $k$](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source#L101)

### L105 Space.Splitting.symm

Exchange $l,k$ and retain the residual embedding. The two total isotropy conditions and the two orthogonality conditions are interchanged. The cross block is still the identity, so this defines the opposite splitting. [Lean source · Exchanging the hyperbolic frames](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=105#L103)

### L107 Space.Splitting.gram_li

The frame $k$ of the opposite splitting is the original $l$. Applying $k^*J\iota=0$ to the opposite splitting gives $l^*J\iota=0$. [Lean source · Residual orthogonality in the opposite splitting](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source#L107)

### L115 Space.Splitting.kCoord

Define $k^\flat=l^*\varepsilon$. The hyperbolic Gram relations show that it extracts the $k$ coordinate even when a vector has $l$ and residual components. [Lean source · Projection onto the $k$ direction](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=115#L113)

### L119 Space.Splitting.iCoord

Define $\iota^\flat=\varepsilon_0\iota^*\varepsilon$. Pairing with the residual space by $\iota^*\varepsilon$ gives the residual coordinate multiplied by $\varepsilon_0$. Applying $\varepsilon_0$ again recovers the coordinate itself. [Lean source · Projection using the standard forms of both spaces](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=119#L117)

### L123 Space.Splitting.lCoord

Define $l^\flat=k^*\varepsilon$. Pairing with $k$ extracts the $l$ coordinate. [Lean source · Projection onto the $l$ direction](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=123#L121)

### L129 Space.Splitting.coord_mul_frame

Multiply each of the three coordinate projections by each of the three frames. The products with their own frames are the identity by $l^*\varepsilon k=k^*\varepsilon l=1$ and $\varepsilon_0\iota^*\varepsilon\iota=\varepsilon_0^2=1$. The other six products vanish by total isotropy and orthogonality to the residual space. [Lean source · The nine projection and frame products](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=133#L126)

### L136 Space.Splitting.conjTranspose_coord

Take the conjugate transpose of the projections. Since $\varepsilon,\varepsilon_0$ are self-adjoint, the results are $(k^\flat)^*=\varepsilon l$, $(l^\flat)^*=\varepsilon k$, and $(\iota^\flat)^*=\varepsilon\iota\varepsilon_0$. [Lean source · Taking adjoints of the coordinate projections](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=138#L135)

### L147 Space.Splitting.coord_mul_frame_mul

Multiply the nine projection and frame identities on the right by an arbitrary matrix of compatible size. By associativity, embedding a matrix in its own frame and projecting back recovers that matrix, and projecting onto either other block gives zero. The remaining three identities express $k^*\varepsilon,l^*\varepsilon,\iota^*\varepsilon$ as $l^\flat,k^\flat,\varepsilon_0\iota^\flat$, respectively. [Lean source · Applying the frame identities to arbitrary columns](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=153#L144)

### L155 Space.Splitting.sum_frame_mul_coord_eq_one

Assemble the frames into a square matrix and the corresponding projections into its block rows. The projection identities show that the row-block matrix is a left inverse to the column-block matrix. A square matrix over the commutative adelic ring with a left inverse has that same right inverse, which gives

$$
kk^\flat+\iota\iota^\flat+ll^\flat=1 .
$$

[Lean source · Using the rank equality to obtain the right inverse](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=157#L155)

### L161 Space.Splitting.ActsOnFrame

The element $g$ acts on the frame $k$ through the matrix $a$ if $gk=ka$. This equation expresses preservation of the column space of $k$ and gives the matrix of the induced action. [Lean source · Action on the totally isotropic frame](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=161#L159)

### L163 Space.Splitting.lCoord_mul_mat

If $gk=ka$, then $g^{-1}k=ka^{-1}$. By $g^*\varepsilon g=\varepsilon$ we have $(g^{-1}k)^*\varepsilon=k^*\varepsilon g$. Substitution gives $l^\flat g=a^{-*}l^\flat$. [Lean source · Taking adjoints in the form and frame identities](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=164#L163)

### L166 Space.Splitting.ActsOnFrame.isUnit

From $gk=ka$ we obtain $g^{-1}ka=k$. Multiplying on the left by $k^\flat$ gives $(k^\flat g^{-1}k)a=1$. This supplies a left inverse of a square matrix over a commutative ring, so $a$ is invertible. [Lean source · Constructing the inverse using $g^{-1}$ and the projection](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=167#L166)

### L173 Space.Splitting.levi

Given $a\in\operatorname{GL}_p(\mathbb A_E)$ and a residual unitary element $g_0$, define the Levi element with matrix

$$
kak^\flat+\iota g_0\iota^\flat+la^{-*}l^\flat.
$$

The two hyperbolic actions are inverse adjoints of each other, so they preserve the cross pairing. The element $g_0$ preserves the residual form. The projection identities make multiplication blockwise, so these matrices define a group homomorphism. [Lean source · Form preservation and multiplication for the Levi element](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=176#L171)

### L182 Space.Splitting.levi_mul_lAdelic

Multiply the Levi matrix on the right by $l$. The sole surviving term uses $l^\flat$ and gives $l a^{-*}$. [Lean source · Levi action on $l$](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source#L182)

### L184 Space.Splitting.levi_mul_iAdelic

Multiply the Levi matrix on the right by $\iota$. The sole surviving term uses $\iota^\flat$ and gives $\iota g_0$. [Lean source · Levi action on the residual space](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source#L184)

### L188 Space.Splitting.levi_mul_kAdelic

Multiply the Levi matrix on the right by $k$. The sole surviving term uses $k^\flat$ and gives $ka$. [Lean source · Levi action on $k$](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=188#L186)

### L194 Space.Splitting.comp

If the residual space $V_0$ has a further splitting $(l',k',\iota')$, embed it into the original space. The resulting hyperbolic frames are $(l,\iota l')$ and $(k,\iota k')$, and the residual embedding is $\iota\iota'$. Orthogonality between the first hyperbolic summand and the residual space lets us combine the Gram identities blockwise. Adding the dimension identities gives the required dimension for the composite splitting. [Lean source · Composing the column blocks of two splittings](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=196#L192)

### L198 Space.Splitting.gram_eq_hypSum

Assemble the rational frames into $M=(l,k,\iota)$. Their Gram relations show block by block that $M^*JM$ is the Gram matrix of the orthogonal sum of $p$ hyperbolic planes and the residual space. [Lean source · Assembling the full Gram identity](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=199#L198)

### L203 Space.Splitting.radicalElt

Given matrices $c,b$, write $H=(b+b^*)/2$. The unipotent element $u(c,b)$ acts on the frames by

$$
k\mapsto k,\qquad
\iota\mapsto\iota+kc^*\varepsilon_0,\qquad
l\mapsto l-\iota c-k\left(j^{-1}H+\tfrac12c^*\varepsilon_0 c\right).
$$

Compose the frame actions with the corresponding projections to obtain the matrix. In the cross pairing of the images of $l$ and $\iota$, the added terms $-\iota c$ and $kc^*\varepsilon_0$ give opposite contributions. In the self-pairing of the image of $l$, the two terms $-\tfrac12 c^*\varepsilon_0 c$ cancel the residual contribution $c^*\varepsilon_0 c$. The term $j^{-1}H$ is skew-Hermitian and cancels with its adjoint. The remaining Gram blocks are preserved directly, so the matrix is unitary. [Lean source · The unipotent action and its Gram identities](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=206#L201)

### L208 Space.Splitting.continuous_radicalElt

The matrix of $u(c,b)$ is built using matrix addition, multiplication, conjugate transposition, and fixed frames. These operations make the map from $(c,b)$ into the unitary group continuous. [Lean source · Continuity of the matrix formula](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=209#L208)

### L213 Space.Splitting.radicalElt_mul_kAdelic

Multiply the unipotent matrix on the right by $k$. Every term besides the identity contains $l^\flat$ or $\iota^\flat$, each of which kills $k$. Thus $u(c,b)k=k$. [Lean source · The radical element fixes the $k$ frame](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=213#L211)

### L217 Space.Splitting.radicalElt_mul_iAdelic

Multiplying the unipotent matrix on the right by $\iota$ uses $l^\flat\iota=0$ and $\iota^\flat\iota=1$. The resulting action is $\iota\mapsto\iota+kc^*\varepsilon_0$. [Lean source · The added $k$ component of the residual embedding](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=218#L215)

### L220 Space.Splitting.radicalElt_mul

Apply the two elements in succession on $l,\iota,k$. In the image of $l$ the residual contributions add to $-\iota(c+c')$. The cross contribution in the $k$ direction comes from applying the first element to $-\iota c'$ in the second element's image, and equals $-kc^*\varepsilon_0c'$. Comparing this with the expansion of $(c+c')^*\varepsilon_0(c+c')/2$ gives the correction in the central coefficient through the Hermitian part of $b+b'+j c^*\varepsilon_0 c'$. Thus

$$
u(c,b)u(c',b')=u(c+c',\,b+b'+j c^*\varepsilon_0c').
$$

[Lean source · Multiplication on the three blocks and combination of cross terms](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=222#L220)

### L224 Space.Splitting.radicalElt_inv

Set $(c',b')=(-c,-b)$ in the multiplication formula. The resulting central parameter $-j c^*\varepsilon_0c$ is skew-Hermitian. The unipotent formula uses its Hermitian part, so the product is the identity and $u(c,b)^{-1}=u(-c,-b)$. [Lean source · Inversion by cancellation of the skew-Hermitian parameter](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=225#L224)

### L227 Space.Splitting.levi_conj_radicalElt

Conjugate by $\operatorname{levi}(a,g_0)$. Its inverse acts on $l$ by $a^*$ and its forward action on the residual block is $g_0$, so the parameter from $l$ to the residual block becomes $g_0c a^*$. The matrix from $l$ to $k$ is multiplied on the left and right by $a,a^*$, respectively. By $g_0^*\varepsilon_0g_0=\varepsilon_0$ the quadratic term transforms the same way, and the central parameter becomes $a b a^*$. [Lean source · Conjugation using the Levi action on each frame](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=228#L227)

### L230 Space.Splitting.exists_levi_mul_radicalElt_eq

Take $a=2I$ and $b'=b/3$. The conjugation formula gives $u(2c,4b/3)$ for the conjugate of $u(c,b')$ by $\operatorname{levi}(a,1)$. The unipotent multiplication formula gives the same parameters for $u(c,b')u(c,b)$ up to the skew-Hermitian term $j c^*\varepsilon_0c$, which has zero Hermitian part. Multiply the conjugation identity on the right by the Levi element to get the required commutation identity. [Lean source · The commutation identity for $2I$ and $b/3$](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=233#L230)

### L235 Space.Splitting.radicalElt_zero_mul

Set $c=0$ in the first element of the unipotent multiplication formula. The cross term vanishes and $u(0,b)u(c',b')=u(c',b+b')$. [Lean source · Setting the cross term to zero](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=236#L235)

### L240 Space.Splitting.exists_eq_radicalElt_mul_levi

Suppose $gk=ka$. By invertibility of $a$ and the identity $l^\flat g=a^{-*}l^\flat$, the matrix of $g$ in coordinates $(l,\iota,k)$ is lower block triangular with diagonal $(a^{-*},g_0,a)$. The Gram identity for $g\iota$ shows that the residual block $g_0$ preserves the form. Right multiplication by $\operatorname{levi}(a,g_0)^{-1}$ gives a unipotent matrix with identity diagonal blocks. Write its blocks from $l$ to the residual space and from $l$ to $k$ as $-c$ and $q$, respectively. Comparing the Gram blocks of the images of $l,\iota$ gives $c^*\varepsilon_0$ for the block from the residual space to $k$, and also gives $q+q^*=-c^*\varepsilon_0c$.

With $b=-jq$ the latter identity gives

$$
q=-\tfrac12\left(j^{-1}(b+b^*)+c^*\varepsilon_0c\right).
$$

This identifies the unipotent matrix with $u(c,b)$. Multiply back by the Levi element to obtain the decomposition, with $g_0=\iota^\flat g\iota$. [Lean source · The unipotent parameters and residual block from the Gram relations](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=249#L238)

## Adapted frames and the Heisenberg action

### L253 Space.Splitting.IsMixedLaw

A family of continuous linear operators $T_x$ satisfies the mixed-model law if, for $y=la+\iota w+kb$, it obeys

$$
T_x\varrho(y)f=\beta_+(2x+a,b)\,\varrho_0(w)\,T_{x+a}f ,
$$

Here $\beta_+$ is the standard Heisenberg bicharacter used on the hyperbolic coordinates. The $l$ component translates the parameter, the $k$ component supplies the phase, and the residual component acts through the residual Heisenberg representation. [Lean source · The mixed-model law in the three projected coordinates](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=254#L251)

### L259 Space.Splitting.frameAt

For a unitary element $g$ and an invertible matrix $t$, concatenate the blocks $lt^{-*},kt,\iota$ and multiply on the left by $g^{-1}$. This matrix supplies the adapted coordinates for the archimedean integral and the finite slices below. [Lean source · The change of frame at scale $t$](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=259#L258)

### L262 Space.Splitting.gram_frameAt

Left multiplication by $g^{-1}$ preserves the Gram matrix. After multiplying $l,k$ on the right by $t^{-*},t$, respectively, their nonzero cross block becomes $t^{-1}t=1$ and the two self-pairings remain zero. The residual block and the orthogonality relations are unchanged, so the Gram matrix is the orthogonal sum of the hyperbolic form and $\varepsilon_0$. [Lean source · The full block Gram matrix in the new frame](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=263#L261)

### L267 Space.Splitting.IsAdapted

The element $g$ is adapted to $t$ if $g^{-1}(lt^{-*},kt,\iota)$ has orthonormal columns for the standard Euclidean metric at every infinite place and integral matrix entries at the finite places. [Lean source · Orthonormality and integrality of the adapted frame](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=267#L265)

### L272 Space.Splitting.exists_isAdapted_and_frame_eq

Take $M=(lt^{-*},kt,\iota)(X_{\rm hyp}\oplus1)$, where $X_{\rm hyp}$ changes the hyperbolic Gram matrix into its standard signed form. The preceding identity gives $M^*\varepsilon M$ as the standard form for the sum of the signed hyperbolic form and $\varepsilon_0$. Sylvester's law of inertia at one infinite place gives a bijection of column indices matching the signs. Reordering the columns of $M$ by this bijection gives a unitary element $g$, and $M$ is recovered from $g$ by the inverse reordering.

Multiplying this identity on the left by $g^{-1}$ expresses the adapted matrix as a reindexing of $X_{\rm hyp}^{-1}\oplus1$. The inverse of the standard hyperbolic frame has orthonormal columns at infinity and integral entries at the finite places, and reindexing preserves both properties. Thus the constructed $g$ is adapted to the given $t$. [The hyperbolic frame and its inverse are orthonormal and integral](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FHyperbolicSpace.lean#l34-isorthointegral "Starts at the first subsection for these definitions or lemmas") · [Lean source · Matching the signs to construct an adapted unitary element](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=288#L269)

### L293 Space.Splitting.levi_mem_Γ

Suppose $a$ is rational and invertible and $g_0$ comes from the rational group of the residual space. In rational splitting coordinates let the hyperbolic actions be $a,a^{-*}$ and use a rational representative of $g_0$ for the residual action. This is a rational isometry. In the adelic frame it gives the three Levi blocks, so the resulting Levi element belongs to $\Gamma$. [Lean source · Expressing the three Levi blocks in rational coordinates](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=295#L292)

### L301 Space.Splitting.radicalElt_mem_Gamma

Let $c$ be a rational matrix, let $b$ be the adelic image of a rational matrix, and use $X_0^{-1}c$ as the residual parameter in the unipotent formula. Passing to rational coordinates, the identity $\varepsilon_0=X_0^*J_0X_0$ cancels the factors $X_0$. Each block is built from rational $c,b$, the rational frames, and $J_0$. The resulting matrix is an isometry, so the adelic matrix is the image of a rational unitary element. [Lean source · Cancelling the adelic frame by the residual Gram identity](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=305#L298)

### L308 Space.Splitting.kAdelic_mulVec_mem_ratVectors

For a rational parameter $b$, multiplication by the adelic frame $k_{\mathbb A}=X^{-1}k_{\rm rat}$ gives $X^{-1}(k_{\rm rat}b)$. This is the standard coordinate vector of the rational vector $k_{\rm rat}b$. [Lean source · The rational representative of the image vector](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=309#L307)

### L328 Space.Splitting.realMatrix

Form a complex block diagonal matrix from the components of the adelic matrix at the infinite places, then reorder the indices to match the coordinate order for archimedean vectors. [Lean source · Block diagonal assembly over the infinite places](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=329#L326)

### L331 Space.Splitting.realVec_realCoordSum

The coordinate equivalence for an archimedean direct sum concatenates the two vectors by their indices. After adelic embedding each index still belongs to the same summand and all finite components are zero. This gives the same vector as forming the direct sum of the two adelic embeddings. [Lean source · Archimedean coordinates of the direct-sum equivalence](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=332#L331)

### L338 Space.Splitting.realVec_realMatrix_mulVec

Each infinite block acts on the vector coordinates at its own place. Thus acting by the archimedean block matrix before embedding gives the same infinite components as acting by the adelic matrix after embedding. All finite components vanish in either calculation. [Lean source · Multiplication in each infinite-place block](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=339#L337)

### L342 Space.Splitting.realMatrix_orthonormal

If $A$ satisfies the adapted frame's orthonormality and integrality conditions, its matrix $A_v$ at each infinite place satisfies $A_v^*A_v=1$. The Gram matrix of the archimedean block matrix is therefore the identity block by block, and is still the identity after reindexing. [Lean source · Using orthonormality at each infinite place](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=343#L341)

### L347 Space.Splitting.beta_eq_coords

Write $y=la+\iota w+kb$ and $y'=la'+\iota w'+kb'$. The same-frame hyperbolic pairings and the terms pairing a hyperbolic component with the residual space vanish. The remaining terms are the two cross pairings of $b$ with $a'$ and $a$ with $b'$, and the residual pairing of $w,w'$. Since the additive character takes sums to products, we obtain

$$
\beta_V(y,y')=\beta_+(b,a')\beta_+(a,b')\beta_0(w,w') .
$$

[Lean source · Factoring the Heisenberg bicharacter through the three projections](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=351#L345)

### L353 Space.Splitting.isMixedLaw_comp_rho

Let $Z$ be invariant under translations along $k$ and intertwine the $\iota$ translations with the residual translations. Set $T_x=Z\varrho(lx)$. Decompose $y$ as $la+\iota w+kb$, then use the Heisenberg multiplication law to move $\varrho(kb)$ next to $Z$ and eliminate it, and move $\varrho(\iota w)$ through $Z$ as a residual translation. The remaining hyperbolic translation is by $l(x+a)$, and the block pairing formula combines the characters into $\beta_+(2x+a,b)$. This proves the mixed-model law for the family. [Lean source · Eliminating the $k$ translation and combining the characters](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=357#L353)

### L364 Space.Splitting.IsAdapted.omega_projReal_of_isMixedLaw

Suppose $g$ is adapted to $t$ and $T$ satisfies the mixed-model law. Write $P^\infty$ for the real vacuum projection on the original space and $P^\infty_0$ for the one on the residual space, and set $N_x f=T_{t^{-*}\operatorname{realVec}(x)}(\omega(g)f)$. Expand $P^\infty f$ as the integral of archimedean Heisenberg translates against the Gaussian $e^{-\|y\|^2/2}$. By the archimedean orthonormality of $g^{-1}(lt^{-*},kt,\iota)$, change variables to the hyperbolic coordinates $(a,b)$ and residual coordinates $w$. This preserves the measure and the Gaussian. The mixed-model law makes the integral in $w$ into $P^\infty_0$, while $a$ translates the mixed parameter and $b$ occurs in the character.

Fix $x$, and in the $a$ integral use $x+a$ as the new variable, denoting it again by $a$. Evaluate the resulting Gaussian times the character in $b$ by the complex Gaussian identity with $A=I/2$. With $q=p\,\#\{v\mid\infty\}$, the two hyperbolic Gaussian factors combine to give

$$
N_x P^\infty f
=e^{-\|x\|^2}\int_{\mathbb C^q}
2^q e^{-\|a\|^2}P^\infty_0N_a f\,d\mu_{\mathrm{real}}(a).
$$

The original projection kernel is integrable, and the Heisenberg action is uniformly bounded in operator norm. These facts justify the changes of variables and the use of Fubini. At $x=0$, applying the residual vacuum projection to the same identity identifies the integral with $P^\infty_0N_0P^\infty f$. Thus the real vacuum gives the claimed Gaussian in the mixed model. [Integral definition of the real vacuum projection](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l149-spaceprojreal) · [Complex Gaussian integral](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean#l54-integral_gauss) · [Lean source · Orthogonal change of variables and evaluation of the Gaussian](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=389#L361)

[Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=391#L364)

### L395 Space.Splitting.IsAdapted.exists_real_zeroTerm

To compute $T_0\omega(g)$ on the archimedean integral $v\otimes f$, start with a Heisenberg translate $v_y=\varrho^\infty(y)v_{\rm vac}$ of the real vacuum. The translation formula for the integral expresses $v_y\otimes f$ as the corresponding Heisenberg translate of $P^\infty f$. Covariance under $\omega(g)$ changes the displacement to $gy$. In the three adapted coordinates of $gy$, the mixed-model law gives a residual translation, a character, and a shifted mixed parameter. The preceding identity makes the real-vacuum coefficient at that parameter equal to $\exp(-\|a_y\|^2)$ times the projected coefficient at zero.

Map $y$ to the corresponding translate of the residual real vacuum multiplied by that Gaussian and the character. This is a continuous bounded kernel giving the required image of $v_y$ for every $y$. The lifting lemma for integrals of vacuum translates gives a bounded linear operator $L$ into the residual real Fock space. Thus for all $v,f$ we have

$$
T_0\omega(g)(v\otimes f)
=(Lv)\otimes\bigl(T_0\omega(g)P^\infty f\bigr).
$$

[A bounded operator from a kernel of vacuum translates](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l220-heisenbergisvacuumexists_lift) · [Lean source · Applying the lifting lemma to the bounded Gaussian kernel](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=405#L392)

## Finite slices and adapted vacua

### L421 Space.Splitting.finFrameVector

Combine the parameters $(a,b,w)$ into a finite adelic vector using the finite part of the adapted frame. The resulting vector is $g_f^{-1}(l_ft_f^{-*}a+\iota_f w+k_ft_f b)$. [Lean source · Assembling the three finite coordinates](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=421#L419)

### L425 Space.Splitting.sliceDatum

Given a finite test function $\Psi$ and mixed parameter $x$, fix the residual parameter $y$. Multiply the value of $\Psi$ at the adapted vector with coordinates $(x,b,y)$ by the character $\psi_0(x^*1_S b)$, and integrate over $b$ integral outside $S$. This partially Fourier transforms the dual variable on $S$, leaving a function of $y$. [Lean source · The finite partial Fourier slice](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=426#L423)

### L437 Space.Splitting.smul_finFrameVector

The frame map is linear over the finite adèles. Multiplying the three parameters by $c$ therefore multiplies the assembled vector by $c$. [Lean source · Moving a scalar through the block matrix](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=438#L436)

### L441 Space.Splitting.adjoint_mulVec_finFrameVector

The finite standard form is the identity. For the finite frame matrix $F$, the Gram matrix $F^*F$ swaps the two hyperbolic components and acts as the identity on the residual component. Thus applying $F^*$ to $F(a,b,w)$ yields $(b,a,w)$. [Lean source · The finite component of the frame Gram identity](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=443#L440)

### L446 Space.Splitting.exists_eq_finFrameVector

The preceding identity gives a left inverse for the assembled frame matrix. Apply its adjoint, then swap the hyperbolic components. The total number of columns equals the rank of the original space, so the matrix also has a right inverse over the finite adèles. Every finite vector is therefore represented by the three coordinate parameters. [Lean source · Surjectivity from a left inverse of a square finite frame matrix](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=449#L445)

### L452 Space.Splitting.star_dot_finFrameVector

Write both vectors as images under $F$. Moving the first $F$ across the pairing as $F^*$ gives $F^*F$ between the two coordinate vectors. It exchanges the hyperbolic components, so the pairing is $a^*b'+b^*a'+w^*w'$. [Lean source · Splitting the pairing into three components](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=454#L451)

### L461 Space.Splitting.IsAdapted.finFrameVector_mem_integralBox

By adaptation, the finite matrix $F$ has integral entries. Hence the assembled vector is integral on $S$ whenever its three coordinates are integral there. Conversely, $F^*$ has integral entries as well, and applying it and then swapping the two hyperbolic components recovers the original coordinates. Thus the assembled vector is integral on $S$ precisely when all three coordinates are integral on $S$. [Lean source · Using integral entries of the frame and its inverse](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=465#L460)

### L470 Space.Splitting.IsMixedLaw.apply_omega_rho_finFrameVector

Move the Heisenberg action of the adapted finite vector past $\omega(g)$. Its displacement in the original splitting has coordinates $t^{-*}a,tb,w$. In the mixed-model law the factors $t^{-1}t$ cancel in the hyperbolic pairing. The finite character is then $\psi_0(\tfrac12 b^*(2x+a))$, the residual displacement is $w$, and the mixed parameter goes from $t^{-*}x$ to $t^{-*}(x+a)$, with finite vectors embedded into the full adèles. [Lean source · Substituting the adapted finite displacement into the mixed-model law](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=475#L469)

### L479 Space.Splitting.IsAdapted.omega_projOn_of_isMixedLaw

Write $P^S$ for the finite vacuum projection on $S\cup\bar S$ and $x'$ for the part of $x$ outside these places. The datum $P^S f$ is invariant under integral Heisenberg translations there. If $x$ fails to be integral at one of these places, self-duality of the standard lattice under the character pairing gives integral $b$ supported there such that $\psi_0(b^*x)\ne1$. Apply the adapted finite translation with only the $b$ coordinate. It fixes the projected datum, but the preceding formula multiplies the mixed coefficient by a nontrivial character, so that coefficient vanishes.

If $x$ is integral on $S\cup\bar S$, take $a$ to be the negative of its component there. The corresponding integral adapted translation moves the mixed parameter to $x'$. Combine it with an arbitrary integral residual displacement $w$ supported there. The mixed-model law expresses the coefficient at $x$ as the residual vacuum projection of the coefficient at $x'$. The two cases give

$$
T_{t^{-*}\operatorname{finVec}(x)}(\omega(g)P^S f)
=1_{\rm int}(x)\,
P^S_0 T_{t^{-*}\operatorname{finVec}(x')}(\omega(g)P^S f).
$$

[Character self-duality of the standard finite lattice](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean#l62-stdlatticemem_stdlattice_iff_psi%E2%82%80) · [Lean source · Integral translations and the vanishing outside the lattice](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=489#L477)

### L491 Space.Splitting.IsAdapted.exists_omega_vacElem_of_isMixedLaw

Split $t^*x$ into archimedean and finite components. The real vacuum projection formula extracts the Gaussian in the archimedean component. Apply the finite projection formula with all finite places to extract the integrality indicator and reduce the remaining finite mixed parameter to zero. The real projection commutes with the finite Heisenberg action, and the mixed-model law transports the adapted displacements. The final residual vector belongs to the vacuum line in both parts, so it equals $c\,v_0$. Combining the Gaussian and the indicator gives

$$
T_x(\omega(g)v)=c\,|e(t^*x)|^2 v_0 ,
$$

Here $e$ is the adelic vacuum function. [Lean source · Combining the real and finite vacuum projections](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=499#L491)

### L504 Space.Splitting.IsAdapted.omega_name_of_isMixedLaw

Suppose $S\cap\bar S=\varnothing$ and let $\Psi$ be a Schwartz–Bruhat function depending only on $S$. Express $\Psi$ as a finite linear combination of finite Schrödinger translates of the standard integral box indicator. Both local replacement of the datum and the slice integral are linear, so it suffices to evaluate one translate. Express its displacement in finite adapted coordinates $(a,b,w)$. The mixed-model law gives the residual displacement, mixed parameter $x+a$, and character $\psi_0(b^*(2x+a)/2)$. The finite projection then imposes integrality of $x+a$ on $S\cup\bar S$. [Heisenberg expansion of the finite test function](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean#l218-spaceexists_schrodingercomb_eq) · [Lean source · Reduction to one translate in adapted coordinates](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=514#L501)

To compute the slice for this translate, use the frame criterion to test finite integrality in each of the three coordinates. In the $b$ direction, remove the translate of the indicator by a change of integration variable, leaving a character integral over the unit lattice. The integral is $1$ for a character trivial on the lattice and zero otherwise. Combined with the indicator in the mixed coordinate, this is the condition that $x+a$ be integral on $S\cup\bar S$. The remaining phase agrees with the one from the mixed-model law. Therefore the local function on the residual space at $S$ is the partial Fourier slice $\Psi_x$. The data at the other finite places come from the mixed coefficient of $P^S f$ evaluated at the component $x'$ of $x$ away from the selected places and their conjugates. Adding the finite linear combination gives

$$
T_{t^{-*}\operatorname{finVec}(x)}\omega(g)(\Psi\otimes f)
=\Psi_x\otimes T_{t^{-*}\operatorname{finVec}(x')}\omega(g)P^S f.
$$

[Fourier integral over a translated box](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean#l54-spacefourier_boxindicator) · [Lean source · Matching the integrality indicators and the character](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=520#L512)

[Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=520#L504)

## Quotient means, absolute convergence, and the theta expansion

### L531 Space.Splitting.isContPeriodic_along_k

Fix the residual parameter $y$. The function $b\mapsto f(\iota y+kb)$ is continuous. For rational $\xi$ the displacement $k\xi$ is rational in the original space. Since $k$ is totally isotropic and orthogonal to $\iota$, the Heisenberg bicharacter of $k\xi$ with $\iota y+kb$ is $1$. Rational Heisenberg invariance of the theta functional therefore gives the same value at $b+\xi$. This makes the function continuous and periodic on the additive quotient along $k$. [Lean source · Orthogonality and rational Heisenberg invariance](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=533#L531)

### L535 Space.Splitting.exists_zeroTerm

Construct a bounded operator with values in the residual Weil data space and with coordinate formula

$$
(Zf)(y)=\operatorname{mean}_{b\in\mathbb A_E^p/E^p} f(\iota y+kb).
$$

Choose an adapted element $g$ at scale $1$ to identify the standard adelic coordinates of the hyperbolic and residual direct sum with the given splitting. Define $\lambda(F)$ to be the mean of $\omega(g)F$ along $k$ at residual coordinate zero. The preceding result gives a continuous function on the quotient. Each evaluation is the bounded theta functional composed with an isometric translation, and the quotient measure has mass one. Hence $\lambda$ is a continuous linear functional. [Mathematical proof · Probability normalization of the additive quotient](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean#l38-iscovolonelattice) · [Lean source · Defining the functional by the adapted quotient mean](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=540#L535)

Fix hyperbolic data $u$ and consider $\lambda(u\boxtimes v)$ as a functional of $v$. By the adapted frame identity, $g$ sends a rational residual displacement to the rational displacement given by the residual embedding, orthogonal to $k$. Hence the functional of $v$ has the rational Heisenberg invariance of residual theta. Uniqueness makes it $c(u)\theta_0(v)$. Dividing its value at a single datum with nonzero theta by that theta value gives $c(u)$, so $c$ is a bounded linear functional of the hyperbolic datum.

For Heisenberg translates of the direct-sum vacuum the translations act separately on the factors of the data product. Apply $c$ to the hyperbolic factor and keep the residual vacuum translate. This specifies a continuous bounded kernel for the images of the translated vacua. The lifting lemma extends it to a bounded linear map. For a residual coordinate $y$, compose evaluation at that coordinate with this map. The identity on vacuum translates shows that this equals the functional obtained by first applying the corresponding residual translation and then $\lambda$. Undo the change by $\omega(g)$ to return to the original splitting. The displacement becomes $\iota y$ and pairs trivially with $kb$, so the evaluation is the asserted quotient mean. [Bounded lifting from the vacuum translates](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l220-heisenbergisvacuumexists_lift) · [Data products of vacua and their translates](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FDataProduct.lean#l85-spacerho_boxprod "Starts at the first subsection for these definitions or lemmas") · [Lean source · Identifying the coordinate evaluations by theta uniqueness](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=552#L541)

[Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=552#L535)

### L556 Space.Splitting.zeroTerm

Choose the continuous linear operator $Z$ from the existence statement with the given quotient mean at every coordinate. This is the zero-term operator for the splitting. [Lean source · Choosing the zero-term operator](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=556#L554)

### L560 Space.Splitting.zeroTerm_apply

The operator $Z$ was chosen using the existence result with its coordinate identity. At residual parameter $y$, the value is the additive quotient mean of $b\mapsto f(\iota y+kb)$. [Lean source · The coordinatewise mean in the definition](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=561#L558)

### L563 Space.Splitting.zeroTerm_rho_kAdelic

Translate by $kx$ and take the zero term. The $k$ self-pairing and its pairing with $\iota$ both vanish, so the translation simply replaces $b$ by $b+x$. Translation invariance of the quotient Haar mean gives the same zero term. [Lean source · Translation along $k$ in the quotient integral](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=565#L563)

### L567 Space.Splitting.zeroTerm_rho_iAdelic

A translation along $\iota$ leaves $b$ fixed by orthogonality to $k$. It changes $y$ to $y+x$ and leaves the residual character $\beta_0(y,x)$. This is the residual Heisenberg action, so the $\iota$ translation becomes $\varrho_0(x)$ after applying the zero-term operator. [Lean source · Taking the residual character out of the quotient mean](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=568#L567)

### L571 Space.Splitting.mixedTerm

For $x\in\mathbb A_E^p$, apply $\varrho(lx)$ and then the zero-term operator to define $f[x]=Z\varrho(lx)f$. This is a bounded linear operator from the original data space into the residual data space. [Lean source · Composing the translation and the zero-term operator](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=571#L570)

### L573 Space.Splitting.mixedTerm_zero

At $x=0$ the operator $\varrho(lx)$ is the identity, so $f[0]=Zf$. [Lean source · Translation by zero](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source#L573)

### L577 Space.Splitting.isMixedLaw_mixedTerm

We proved that $Z$ is invariant under $k$ translations and sends $\iota$ translations to the corresponding $\varrho_0$ action. The construction of the mixed-model law from these two properties shows that $x\mapsto Z\varrho(lx)$ obeys it. [Lean source · The two zero-term translation identities imply the mixed-model law](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=578#L575)

### L583 Space.Splitting.exists_tsum_mixedTerm_le

Use the adapted vacuum $u=\omega(g)v$ at scale $1$. The vacuum normalization of the Weil action gives $u(0)\ne0$. The adapted vacuum formula expresses $u[x]$ as $|e(x)|^2$ times a fixed residual vector. The adelic vacuum is square integrable, so $x\mapsto u[x]$ is integrable. For any displacement $z$, the mixed-model law gives $\|Z\varrho(z+lx)u\|=\|u[l^\flat z+x]\|$ because the character and residual translation preserve the norm. [Nonzero evaluation at the origin for the transformed vacuum](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean#l81-heisenbergisvacuumconj_delta_mul_weilrep_vacelem)

These are the hypotheses of the Wiener-type bound with bounded operator $Z$ and direction map $x\mapsto lx$. It gives a compact set $B$ and constant $M$ such that for every additive homomorphism $\phi$,

$$
\sum_\xi \|f[\phi(\xi)]\|\le \#\phi^{-1}(B)\,M\|f\|.
$$

[Wiener-type bound for the sum](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FOrthogonalSum.lean#l37-heisenbergisvacuumwiener_bound) · [Lean source · Verifying the hypotheses using an adapted vacuum](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=590#L580)

### L592 Space.Splitting.tsum_enorm_mixedTerm_le

Choose $\phi$ to be the diagonal embedding of the rational parameters. Its image meets the compact set $B$ in finitely many points. Absorb that cardinality into $M$ to obtain $\sum_{\xi\in E^p}\|f[\xi]\|\le M\|f\|$. [Mathematical proof · Finite intersection of the rational lattice with a compact set](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean#l119-iscovolonelatticefinite_preimage) · [Lean source · Absorbing the fixed finite cardinality into the constant](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=594#L592)

### L596 Space.Splitting.summable_norm_mixedTerm

The preceding sum of extended nonnegative norms has a finite bound. Each summand is the image of an ordinary norm, so the real norm family is summable. [Lean source · Summability from a finite sum in the extended nonnegative reals](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=597#L596)

### L604 Space.Splitting.hasSum_theta_mixedTerm

Apply Fourier inversion to the continuous periodic function $F(b)=f(kb)$ along $k$. Use the dual family $\chi_\xi(b)=\beta_+(b,\xi)^2$ for $\xi\in E^p$ with the convention that the coefficient is the mean of the character times the function. To identify the coefficient, apply the rational Heisenberg displacement $l\xi$ in the evaluation $f(kb)$. Rational theta invariance removes the translation by $l\xi$ after commuting it past the evaluation displacement. The commutation contributes $\beta_+(\xi,b)^{-2}=\chi_\xi(b)$. The evaluation of $Z\varrho(l\xi)f$ at the residual origin is thus the quotient mean of $\chi_\xi F$, namely the Fourier coefficient $\theta_0(f[\xi])$.

The coefficients are absolutely summable because $\theta_0$ is bounded and $\sum_\xi\|f[\xi]\|<\infty$. At $b=0$ every dual character has value $1$, so Fourier inversion gives

$$
\theta_V(f)=F(0)=\sum_{\xi\in E^p}\theta_0(f[\xi]).
$$

[Mathematical proof · Fourier inversion for a dual family](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean#l66-isdualfamilyfourier_inversion) · [Lean source · Identifying the coefficients and inverting at zero](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=611#L599)

### L615 Space.Splitting.IsAdapted.mixedTerm_omega_vacElem

The general adapted vacuum formula gives $(\omega(g)v)[x]=c\,|e(t^*x)|^2 v_0$. If $c=0$, all of the mixed coefficients vanish. The mixed-model law expresses the coefficients of every Heisenberg translate of $\omega(g)v$ using translates of the original coefficients, the residual action, and a character. They therefore vanish as well. By the theta expansion all those translates have zero theta value, so every coordinate evaluation of $\omega(g)v$ vanishes. Evaluation separates data and $\omega(g)$ preserves the nonzero norm from the vacuum inner product, a contradiction. Thus $c\ne0$. [Lean source · Nonvanishing by the theta expansion and the vacuum inner product](/?file=src%2FLib%2FWeil%2FMixedModel%2FZeroTerm.lean&view=source&end=619#L613)
