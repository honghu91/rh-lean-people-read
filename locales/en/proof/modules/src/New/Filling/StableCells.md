# The big cell, the link, and unipotent invariance

Write $V=A\oplus W\oplus A^*$, where $A=\langle e_a\rangle$ and $A^*=\langle e_a^*\rangle$ are dual totally isotropic summands, and $W=X_0\oplus Ez$ is the nondegenerate middle summand. Use subscript $W$ for the middle coordinates and let $v_-$ denote the $A^*$ coordinates. The matrix $\gamma$ preserves the Hermitian form on the full space. [Definitions of the frame pair and the link](/proof/notes?file=src%2FNew%2FFilling%2FEichlerFlag.lean#l52-framepair "Starts at the first subsection for these definitions or lemmas")

The lattice basis, frame pair, and link are defined in the construction of the Eichler lattice. [Defining the link from a pair of isotropic frames](/proof/notes?file=src%2FNew%2FFilling%2FEichlerFlag.lean#l63-link)

## Coordinates of the link

### L15 splitGram_mulVec

Let $J_W$ be the Gram matrix on $W$. In the hyperbolic dual coordinates, the outer blocks of the full Gram matrix exchange the coordinates on $A$ and $A^*$, and the middle block acts by $J_W$. Thus for $v=(v_+,v_W,v_-)$ one has $Jv=(v_-,J_Wv_W,v_+)$. [Lean source · Multiplying the Gram matrix by a vector in blocks](/?file=src%2FNew%2FFilling%2FStableCells.lean&view=source&end=16#L15)

### L18 linkMatrix_mulVec

The top block of the link matrix takes the middle coordinates of $v$. The bottom block first applies $\gamma^{-1}$ and then takes the middle coordinates. Its value on $v$ is therefore $(v_W,(\gamma^{-1}v)_W)$. [Lean source · The two projections in the link matrix](/?file=src%2FNew%2FFilling%2FStableCells.lean&view=source&end=19#L18)

### L21 isotropicFramePair_mulVec_eq_zero_iff

The isotropic frame pair has columns $e_a$ and $\gamma e_a$. Multiplying its conjugate transpose by $J$ and applying it to $v$ gives the pairings $\langle e_a,v\rangle$ and $\langle\gamma e_a,v\rangle$. The first set is $v_-$. By unitarity the second set is $\langle e_a,\gamma^{-1}v\rangle$, which gives $(\gamma^{-1}v)_-$. Membership in the kernel is therefore equivalent to vanishing of both sets of outer coordinates. [Lean source · Moving the pairing to $\gamma^{-1}v$ using unitarity](/?file=src%2FNew%2FFilling%2FStableCells.lean&view=source&end=24#L21)

### L28 mem_link

By the kernel condition and the action of the link matrix, $(p_L,p_R)\in\mathrm{link}(\gamma)$ if and only if some $v$ satisfies $v=(a',p_L,0)$ and $\gamma^{-1}v=(a,p_R,0)$. Equivalently there is an $a$ for which the middle and final blocks of $\gamma(a,p_R,0)$ are $(p_L,0)$. [Lean source · Rewriting the existence condition using $\gamma^{-1}v$](/?file=src%2FNew%2FFilling%2FStableCells.lean&view=source&end=32#L28)

## Preserving the frame and the discriminant

### L34 IsNormalForm.inv

Suppose $\gamma$ satisfies the normal form condition with common coefficient $c$ satisfying $c\bar c=1$. For each $a\ge j$ there is a witness $F x=\gamma F y$ with $x_a=c$ and $y_a=1$, and all higher coordinates of both vectors zero. Apply $\gamma^{-1}$ and multiply by $\bar c$ to get [Common coefficient and shared frame vectors in the normal form](/proof/notes?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean#l61-isnormalform)

$$
F(\bar c y)=\gamma^{-1}F(\bar c x).
$$

The coefficients at $a$ become $\bar c$ and $1$, and the higher coordinates still vanish. Thus $\gamma^{-1}$ satisfies the normal form condition with coefficient $\bar c$. [Lean source · Exchanging the coordinate vectors and multiplying by the conjugate unit](/?file=src%2FNew%2FFilling%2FStableCells.lean&view=source&end=36#L34)

### L38 Filling.exists_frameImage_eq_of_isNormalForm

Fix the target coefficient vector $y$. Adjust the coefficients on the $\gamma F$ side in descending frame order. Initially there are no higher coordinates to match, so take zero vectors on both sides. Suppose $F x=\gamma F y'$ already holds and the coordinates strictly above $a$ agree with $y$. Take a normal form witness $F x^{(a)}=\gamma F z^{(a)}$ with $z^{(a)}$ equal to $1$ at $a$ and zero in higher coordinates. Add the frame images of $(y(a)-y'(a))x^{(a)}$ and $(y(a)-y'(a))z^{(a)}$ on the two sides. This preserves the equality and the higher coordinates and changes entry $a$ of $y'$ to $y(a)$. Continue down to $j$ to obtain the two vectors. [Lean source · Descending induction over the frame indices](/?file=src%2FNew%2FFilling%2FStableCells.lean&view=source&end=44#L38)

### L46 IsNormalForm.besselU_mul

The unipotent element $u$ acts on the frame by $uF=F M_u$, where $M_u$ is upper unitriangular. If $F x=\gamma F y$ witnesses the normal form at $a$, then $F(M_u x)=u\gamma F y$. Since the coordinates of $x$ above $a$ vanish, the higher coordinates of $M_u x$ also vanish and coordinate $a$ is still $x_a$. Thus the same coefficient $c$ works for $u\gamma$. [Upper unitriangularity of the frame matrix](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean#l159-framematrix_unitriangular) · [Lean source · Applying the unipotent matrix to the normal form witness](/?file=src%2FNew%2FFilling%2FStableCells.lean&view=source&end=49#L46)

### L51 Filling.link_besselU_mul

Take $(p_L,p_R)\in\mathrm{link}(\gamma)$ with witness $v=(a',p_L,0)$ and $\gamma^{-1}v=(a,p_R,0)$. Put $\tau=u^{-1}\gamma u'$. Both $u^{-1}v$ and $\tau^{-1}u^{-1}v=(u')^{-1}\gamma^{-1}v$ still have final block zero and middle blocks $p_L,p_R$. Indeed, a Bessel unipotent matrix preserves the middle coordinates when the final block is zero. This gives the inclusion into $\mathrm{link}(\tau)$. Applying the argument with $u^{-1},(u')^{-1}$ proves the reverse inclusion. [Lean source · Transporting the witnesses of the link by unipotent matrices](/?file=src%2FNew%2FFilling%2FStableCells.lean&view=source&end=55#L51)

### L57 Filling.frameDisc_frameGram_besselU_mul

The discriminant depends on the full frame determinant and the leading principal minor of the preceding order. Unipotent multiplication on either side preserves all leading principal minors, so both determinants and their combination in the discriminant are preserved. [Unipotent invariance of leading principal minors](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FEichlerMaps.lean#l34-fillingleadingminor_framegram_besselu_mul) · [Lean source · Applying the invariance to both leading minors](/?file=src%2FNew%2FFilling%2FStableCells.lean&view=source&end=60#L57)

### L64 Filling.isStable_hasLevel

The condition for level $j$ requires normal form, a nonzero leading minor of order $j$, and a discriminant that is nonzero exactly when $j>o$. Left unipotent multiplication preserves normal form. Applying this to the inverse and inverting back shows preservation under right unipotent multiplication too. The leading minor and the discriminant are invariant under unipotent multiplication on both sides. Thus $u^{-1}\gamma u'$ lies at level $j$ exactly when $\gamma$ does, with the reverse direction obtained by using the inverse unipotent factors. [Level condition in the filling argument](/proof/notes?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean#l92-fillinghaslevel) · [Lean source · Preserving the normal form, the leading minor, and the discriminant](/?file=src%2FNew%2FFilling%2FStableCells.lean&view=source&end=67#L64)

## Orthogonality of the link and the middle block on the big cell

### L71 mem_link_iff_orthogonal

Work over the CM field of the filling data, where $J$ is nondegenerate. On $V\oplus V$ use $J\oplus(-J)$ and put $L_\gamma=\{(\gamma v,v):v\in V\}$. Unitarity gives $\langle\gamma v,\gamma w\rangle-\langle v,w\rangle=0$, so $L_\gamma$ is totally isotropic. Its dimension is $\dim V$, half the total dimension, hence $L_\gamma^\perp=L_\gamma$. Put $I=A\oplus A$. Then $I^\perp=A^\perp\oplus A^\perp$, and $I^\perp/I$ is identified with $W\oplus W$ with form $J_W\oplus(-J_W)$. The coordinate description identifies $\mathrm{link}(\gamma)$ with the image of $L_\gamma\cap I^\perp$ in this quotient, so the link is totally isotropic as well. [Coordinate description of the link](/proof/notes?file=src%2FNew%2FFilling%2FStableCells.lean#l28-mem_link) · [Lean source · Using unitarity to prove orthogonality of vectors in the link](/?file=src%2FNew%2FFilling%2FStableCells.lean&view=source&end=74#L69)

Let $p$ be orthogonal to all vectors in the link and take a lift $\tilde p\in I^\perp$. Then $\tilde p$ is orthogonal to $L_\gamma\cap I^\perp$. In a finite-dimensional nondegenerate space we have

$$
(L_\gamma\cap I^\perp)^\perp=L_\gamma^\perp+(I^\perp)^\perp=L_\gamma+I .
$$

Thus $\tilde p=\ell+i$ with $\ell\in L_\gamma$ and $i\in I$. Since $\tilde p,i\in I^\perp$, we also have $\ell\in I^\perp$. Therefore $p$ comes from $L_\gamma\cap I^\perp$ and lies in the link. The equivalent formulation in Lean prescribes the two middle projections and solves for a common lift by the annihilator condition. [Solving the simultaneous linear equations from the annihilator condition](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean#l37-exists_mulvec_eq_of_annihilator) · [Lean source · Obtaining a common lift of the two projections from orthogonality](/?file=src%2FNew%2FFilling%2FStableCells.lean&view=source&end=79#L75)

[Lean source](/?file=src%2FNew%2FFilling%2FStableCells.lean&view=source&end=79#L71)

### L87 Filling.frameDisc_weylElem_mul

When $\sigma$ fixes the hyperbolic pairs, the frame Gram matrix of $w_p\sigma$ is $\operatorname{diag}(p_0,\ldots,p_{o-1},t)$ with $t=\langle z,\sigma z\rangle$. Write $d=\prod_{a<o}p_a$. The last two leading minors are $d$ and $dt$. Substituting in the discriminant gives

$$
(dt)\overline{(dt)}-N^2d\bar d=d\bar d(t\bar t-N^2).
$$

[Diagonal frame Gram matrix on the big cell](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean#l541-fillingframegram_weylelem_mul) · [Lean source · Substituting the two diagonal determinants](/?file=src%2FNew%2FFilling%2FStableCells.lean&view=source&end=91#L84)

### L96 Filling.link_big_cell_eq_iff

Substitute $\gamma=w_p\sigma$ into the coordinate description of the link. The element $\sigma$ fixes all hyperbolic pairs and preserves $W$. The Weyl element $w_p$ maps the $a$th coordinate in $A$ into $A^*$ with unit multiplier $p_a$ and acts as the identity on $W$. Hence $\gamma(a,p_R,0)$ has final block $\operatorname{diag}(p_a)a$ and middle block $\sigma p_R$. Vanishing of the final block forces $a=0$, leaving $p_L=\sigma p_R$. The link is the graph of $\sigma|_W$. Two such graphs agree exactly when the middle actions agree. Both elements already act as the identity on every hyperbolic pair, so this is equivalent to $\sigma=\tau$. [Lean source · Eliminating the Weyl parameters and recovering the middle action](/?file=src%2FNew%2FFilling%2FStableCells.lean&view=source&end=100#L93)
