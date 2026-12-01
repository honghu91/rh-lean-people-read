# Frame stabilizers by layer, unipotent subgroups, and Weyl elements

Let the space have $\varrho$ hyperbolic pairs $e_a,e_a^*$ indexed from zero. The remaining part is $X_0$ together with the final frame vector $z$. Write $f_1,\ldots,f_{\varrho+1}$ for the full frame.

## Basis indices and Weyl elements

### L17 floorOf

Assign both vectors of the hyperbolic pair $e_a,e_a^*$ layer $a$, assign $z$ layer $\varrho$, and assign the basis vectors of $X_0$ layer $\varrho+1$. [Lean source · Assigning layers to basis indices](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=17#L15)

### L21 oppositeIndex

The dual index swaps $e_a,e_a^*$ in each pair and fixes the middle indices. [Lean source · Definition of the dual index](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=21#L19)

### L27 orbitPoint

Define the layer-$b$ orbit point as $g^{-1}f_{b+1}$. In matrix coordinates it is the corresponding frame column of $g^{-1}$. [Lean source · Taking the designated column of the inverse](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=27#L26)

### L29 floorOf_level_cases

Write $t_i$ for the layer and $\ell_i$ for the triangular order degree of a basis index. If $i=e_a$, then $t_i=\ell_i=a$. If $i=e_a^*$, then $t_i=a$ and $\ell_i=2\varrho-a$, whose sum is $2\varrho$. Middle indices have degree $\varrho$ and layer $\varrho$ or $\varrho+1$. [Lean source · Layers and degrees for the three kinds of indices](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=31#L29)

### L35 oppositeIndex_spec

Swapping twice recovers the original index. The two paired indices have layer $a$ and their degrees sum to $a+(2\varrho-a)=2\varrho$. Middle indices are fixed and have degree $\varrho$. [Lean source · The three dual-index identities](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=37#L35)

### L40 splitGram_eq_ite_oppositeIndex

A row or column in the hyperbolic part pairs only with its dual basis vector, with value $1$. Its entry is therefore the indicator for the dual index. [Lean source · Entries of the hyperbolic Gram block](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=41#L39)

### L45 weylOn

For each selected hyperbolic layer with $p(a)$ a unit, use $e_a\mapsto p(a)e_a^*$ and $e_a^*\mapsto\overline{p(a)}^{-1}e_a$, fixing the other basis vectors. The cross pairing is preserved by $\overline{p(a)}\overline{p(a)}^{-1}=1$ and the self-pairings are still zero. Pairings between layers and the middle block are unchanged. Replacing $p(a)$ by its conjugate gives the inverse, so the map is unitary. [Lean source · Column formulas, inverse, and preservation of the form](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=50#L43)

### L54 weylElem

The length-$l$ element $w_p$ makes the preceding swap at the pairs with $a<l$ using unit coefficients $p_a$. [Lean source · Selecting the first $l$ layers](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=54#L52)

### L58 floorWeyl

The single-layer Weyl element swaps only pair $l$ with coefficient $c$. If this pair is absent or $c$ is a nonunit, the selection is empty and the element is the identity. [Lean source · Selecting only layer $l$](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=58#L56)

### L60 inverse_star_unit

By $\bar u\,\overline{u^{-1}}=1=\overline{u^{-1}}\,\bar u$ the inverse of $\bar u$ in the ring is $\overline{u^{-1}}$. [Lean source · Conjugation preserves the inverse of a unit](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source#L60)

## Subgroups and stabilizers

### L66 Shape.Form.GT

The subgroup $H_l$ fixes each basis vector of layer less than $l$. In those columns its matrices are the identity. [Lean source · The stabilizer from the specified matrix columns](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=66#L64)

### L70 Shape.Form.unipotentBelow

Keep the original degrees for basis vectors in layers below $l$ and make the rest one middle block of degree $\varrho$. Intersect the upper unitriangular group in this block order with the unitary group to obtain $\mathcal N_{<l}$. [Lean source · Collapsing the remaining degrees to define the unipotent subgroup](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=71#L68)

### L74 floorUnipotent

The layer-$l$ unipotent group is $\mathcal N_l=H_l\cap\mathcal N_{<l+1}$. It fixes the earlier layers and satisfies the new unitriangular condition. [Lean source · Intersection of the two subgroups](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=74#L73)

### L78 Shape.Form.unitriGroup

For $l\le\varrho+1$, $Q_l$ requires upper unitriangular action on the frame prefix of length $l$. For a column $j$ with layer and degree below $l$, all entries with $\ell_i\ge\ell_j$ agree with the identity. For $l>\varrho+1$ impose the unitriangular conditions on every column. [Lean source · Selecting the entries for the unitriangular condition](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=79#L76)

### L86 mem_floorGroup

By definition, $g\in H_l$ means $g_{ij}=I_{ij}$ for all row indices $i$ and column indices $j$ of layer below $l$. [Lean source · The fixed-column condition](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source#L86)

### L88 floorGroup_apply

If column $j$ has layer less than $l$, use the definition. If row $i$ has layer less than $l$ and $i$ is hyperbolic, its dual vector $e_{i^\vee}$ is fixed by $g^{-1}$. Preservation of the form gives $h(e_{i^\vee},g e_j)=h(g^{-1}e_{i^\vee},e_j)=h(e_{i^\vee},e_j)$. This pairing extracts coordinate $i$, so the row agrees with the identity. [Lean source · Fixed dual columns give the row conditions](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=91#L88)

### L93 mem_unipotentBelow

Use $\lambda_l(i)$ for the collapsed degree. Membership means $\lambda_l(j)\le\lambda_l(i)\Rightarrow g_{ij}=I_{ij}$ entrywise. The lower blocks are zero and the diagonal blocks identities. [Lean source · The block unitriangular condition](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=94#L93)

### L96 mem_unitriGroup

Unfold $Q_l$. When $\ell_j\le\ell_i$, require $g_{ij}$ to agree with $I_{ij}$ if column $j$ has layer and degree below $l$ or if $l>\varrho+1$. These conditions also suffice. [Lean source · Matrix entries on the frame prefix](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=97#L96)

### L99 floorOf_besselFrame

If $b<\varrho$, the frame entry at $b+1$ is $e_b$ with layer $b$. If $b=\varrho$, it is $z$, again of layer $b$. [Lean source · The ordinary frame vectors and the final vector](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source#L99)

### L107 orbitPoint_eq_iff

Multiply $g^{-1}f_{b+1}=e$ by $g$ to obtain the equivalent equation $ge=f_{b+1}$, since $g$ and $g^{-1}$ are inverses. [Lean source · Multiplying the orbit identity by the inverse map](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=108#L107)

### L110 mem_unitriGroup_succ_iff

Let $s\in H_b$. In the prefix conditions of $Q_{b+1}$ the earlier frame columns are fixed. The new frame column is $f_{b+1}$. Its off-diagonal entries on rows of degree below $b$ already vanish by the row conditions of $H_b$. The remaining entries must be the identity entries by $Q_{b+1}$, equivalent to $sf_{b+1}=f_{b+1}$ and to fixing the orbit point. [Lean source · The only added frame column in the two sets of conditions](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=112#L110)

### L114 inv_mul_mem_of_orbitPoint_eq

The orbit equation is $\sigma f_{b+1}=\tau f_{b+1}$, hence $\sigma^{-1}\tau f_{b+1}=f_{b+1}$. The product is in $H_b$, so the preceding result gives $\sigma^{-1}\tau\in Q_{b+1}\cap H_b$. [Lean source · The stabilizer of a common orbit point](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=116#L114)

### L118 mem_unitriGroup_of_mem_besselU

The Bessel unipotent group satisfies all unitriangular entry conditions in the full degree order. The conditions of $Q_l$ are among these, so every Bessel unipotent element lies in $Q_l$. [Lean source · Restricting the full unitriangular condition](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source#L118)

### L122 unipotentBelow_eq_besselU

If $l\ge\varrho$, the hyperbolic pairs keep their degrees and the middle indices already have degree $\varrho$. The two degrees agree entrywise, hence so do the unitriangular conditions. [Lean source · Comparing the two degrees](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=122#L120)

### L124 unipotentBelow_le_besselU

Collapsing the middle segment to degree $\varrho$ preserves the weak order. Thus $\ell_j\le\ell_i$ implies $\lambda_l(j)\le\lambda_l(i)$. The collapsed unitriangular conditions imply the original conditions. [Lean source · Comparing the two unitriangular conditions by index](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source#L124)

### L126 unipotentBelow_le_unitriGroup

The subgroup $\mathcal N_{<j}$ lies in the Bessel unipotent group, which lies in every $Q_l$. Compose the inclusions. [Lean source · Comparison through the full Bessel unipotent group](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source#L126)

### L128 unitriGroup_anti

As $l$ grows, the set of columns requiring unitriangularity grows. Thus a larger layer index gives a smaller subgroup. [Lean source · Comparing the entry sets on the prefixes](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source#L128)

### L130 floorGroup_anti

If $l\le l'$, fixing all columns below layer $l'$ fixes those below $l$. Thus $H_{l'}\subseteq H_l$. [Lean source · Comparing the stabilizers by inclusion of column sets](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source#L130)

### L132 floorGroup_zero

There are no negative layers, so the fixed-column condition for $H_0$ is vacuous. It is the full group. [Lean source · The empty column restriction](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source#L132)

### L134 floorGroup_eq_bot

All basis indices have layer at most $\varrho+1$. For $l\ge\varrho+2$ membership fixes every column, giving only the identity. [Lean source · Recognizing the identity matrix columnwise](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=135#L134)

### L138 unitriGroup_top_eq_besselU

At $l=\varrho+2$, $Q_l$ imposes the full unitriangular condition on all columns. This is the Bessel unipotent group. [Lean source · Unfolding the full triangular condition at the top](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=138#L137)

### L140 unitriGroup_inf_floorGroup_last

In $H_\varrho$ all first $\varrho$ hyperbolic pairs are fixed. Intersecting with $Q_{\varrho+1}$ also fixes the last frame vector $z$. Exactly the columns of layers less than $\varrho+1$ are fixed, giving $H_{\varrho+1}$. [Lean source · Combining the stabilizer conditions at the same layer](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=141#L140)

### L143 mem_unitriGroup_of_mem_floorGroup

If both layer and degree of a column are below $l$ then its layer is below $l$, so $H_l$ already fixes it. If $l>\varrho+1$, $H_l$ fixes all columns. Both branches satisfy $Q_l$. [Lean source · The required unitriangular entries from fixed columns](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source#L143)

### L145 eq_one_of_mem_floorGroup_inf

If $j\le l$, $H_l$ fixes the earlier layers, and the rest forms a single middle degree block in $\mathcal N_{<j}$. That block is the identity. If $l\ge\varrho$, $H_l$ fixes every hyperbolic pair and the remaining space likewise forms a single block. Together the conditions make every entry an identity entry. [Lean source · The fixed rows and columns and the middle identity block](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=146#L145)

### L148 floorUnipotent_superdiag_eq_zero

Let $s\in\mathcal N_l$ and consider the superdiagonal entry for adjacent frame coordinates $a,a+1$. If $a<l$, row $a$ is fixed by the early-row condition of $H_l$. If $a>l$ both coordinates lie in the middle diagonal block for $\mathcal N_{<l+1}$, so the off-diagonal entry is zero. Thus only $a=l$ can contribute. [Lean source · Separating the earlier rows from the middle block](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=149#L148)

### L151 conj_mem_unipotentBelow

The element $\sigma\in H_l$ is the identity on earlier layers and acts within the collapsed middle block, so it is block diagonal. Conjugation by invertible block diagonal matrices preserves zero blocks and identity diagonal blocks. Thus $\sigma g\sigma^{-1}$ is still in $\mathcal N_{<l}$. [Lean source · Block diagonal conjugation preserves unitriangularity](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=152#L151)

### L154 conj_mem_floorUnipotent

If $\sigma\in H_{l+1}$ then $\sigma\in H_l$. Conjugation by it preserves $H_l$ and, by the preceding argument, $\mathcal N_{<l+1}$. Thus it preserves their intersection $\mathcal N_l$. [Lean source · Checking both conditions in the intersection](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=156#L154)

### L158 superdiag_conj_eq

For $a<l$, $s\in H_{l+1}$ fixes row $a$ and column $a+1$ used in the frame superdiagonal entry, giving $(sgs^{-1})_{a,a+1}=g_{a,a+1}$. For $a\ge l$ both coordinates are in the middle block of $\mathcal N_{<l}$. Conjugation stays in the subgroup, so both off-diagonal entries vanish. [Lean source · Preserving earlier entries and vanishing on the middle block](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=162#L158)

## Orbit vectors and matrix coordinates

### L168 splitGram_col

If $i$ is hyperbolic, column $i$ is $1$ in the dual row and zero elsewhere. It is the coordinate unit vector of the dual index. [Lean source · A column of the hyperbolic Gram matrix](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=169#L168)

### L171 splitGram_mulVec_pair

In the hyperbolic part, row $i$ and column $i$ both have a single nonzero entry $1$ at the dual index. Multiplying a vector by the Gram matrix on either side therefore reads the dual coordinate at $i$. [Lean source · Matrix multiplication on columns and rows](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=173#L171)

### L175 inclMatrix_val_mulVec

The inclusion matrix embeds coordinates of layers at least $l$ into the full space. At a retained index $i$ the sum has one term $u_i$. At any other row it is zero. [Lean source · Evaluating the row sums of the inclusion matrix](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=177#L175)

### L181 inclMatrix_mulVec_floor_block

Suppose $l\le\varrho$ and $s\in H_l$. In rows of layer at least $l$, multiplying a zero-padded vector by $s$ only uses columns of layers at least $l$. This is precisely the residual principal block of $s$. The row condition for $H_l$ keeps earlier coordinates zero. Thus multiplying by $s$ after inclusion agrees with multiplying in the residual block and then including. [Lean source · Comparing the retained rows with the zero-padded rows](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=184#L181)

### L188 floorGroup_apply_besselFrame

For $s\in Q_{b+1}$, $sf_{b+1}$ is $f_{b+1}$ plus a linear combination of earlier frame vectors. The element $\sigma\in H_b$ fixes those vectors. Hence $\sigma s f_{b+1}$ and $\sigma f_{b+1}$ differ only in earlier coordinates. Since $\sigma f_{b+1}$ has zero earlier coordinates, it is obtained from $\sigma s f_{b+1}$ by keeping the coordinates of layers at least $b$. [Lean source · Removing the earlier matrix entries from the sum](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=191#L186)

### L193 floorWeyl_mem_floorGroup

The single-layer Weyl element changes only pair $l$, fixing all columns in layers below $l$. Hence it is in $H_l$. [Lean source · Fixed columns in earlier layers](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source#L193)

### L195 commute_weylOn

The selected hyperbolic layers are below $l$, so $\operatorname{weylOn}$ acts only on them. The element $s\in H_l$ is the identity there on both rows and columns, hence preserves the complement. Each transformation is the identity on the block of the other, so they commute. [Lean source · Comparing products on the permuted indices](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=198#L195)

### L200 weylElem_zero

Length zero selects no hyperbolic layer and fixes every basis vector, giving $w_0=1$. [Lean source · The empty selection gives the identity](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source#L200)

### L202 weylElem_succ

Length $l+1$ has the same action on the first $l$ layers as length $l$, with one extra swap at layer $l$ using $p_l$. Other layers are fixed. Comparing columns in the three regions gives the single-layer factor times the old Weyl element. [Lean source · Separating off the new layer factor](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=203#L202)

### L205 weylElem_update

Length $l$ uses only the parameters $p_a$ with $a<l$. Changing parameter $l$ leaves all entries unchanged. [Lean source · Parameters of unselected layers do not enter the matrix](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=206#L205)

### L208 commute_weylElem

At length $l$ each selected layer is below $l$. Apply commutation of the Weyl element with $H_l$. [Lean source · Using the selection condition $a<l$](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source#L208)

### L210 weylElem_star

Replacing each $p_a$ by $\bar p_a$ gives a second swap on each pair with factors that cancel those of the original. All other coordinates are fixed, so this gives the inverse. [Lean source · The inverse on each hyperbolic block](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source#L210)

### L212 weylElem_mul_left_comm

Since $s\in H_l$ commutes with $w_p$, associativity gives $w_p(sg)=s(w_pg)$. The inverse $w_p^{-1}$ also commutes with $s$, so the same associativity applies. [Lean source · Reordering products with the Weyl element and its inverse](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=214#L212)

### L219 frameGram_eq_form_orbitPoint

The frame diagonal entry is $h(f_{b+1},\sigma\tau^{-1}f_{b+1})$. Since $\sigma$ preserves the form, apply $\sigma^{-1}$ to both variables to get $h(\sigma^{-1}f_{b+1},\tau^{-1}f_{b+1})$, the pairing of the orbit points. [Lean source · Using the isometry to transfer the action to the first argument](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=221#L216)

### L223 frameGram_floorWeyl

The single-layer Weyl element at $a$ sends $e_a$ to $c e_a^*$. By $h(e_a,e_a^*)=1$ the frame diagonal entry is $h(e_a,c e_a^*)=c$. [Lean source · The single-layer swap and the resulting pairing](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=224#L223)

### L226 level_le_or_exists_dual

Nondual indices have degree their early layer index or $\varrho$. Thus any index of degree above $\varrho$ is $e_b^*$ with layer $b$. [Lean source · Identifying a dual index from its degree](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=227#L226)

### L229 unipotentBelow_mulVec_apply

Let $g\in\mathcal N_{<j}$ and let $v$ vanish in the early dual coordinates $e_b^*$. Compare $(gv)_i$ with $v_i$ using row $i$ of $g-I$. At a residual index $i$ the collapsed degree is $\varrho$. If its original degree exceeds $\varrho$, its collapsed degree is at least $\varrho$. In both cases only columns with higher collapsed degree can contribute, and these are earlier dual columns. The corresponding coordinates of $v$ vanish, so the row output is unchanged. [Lean source · Using the collapsed degrees to eliminate the entrywise difference](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=231#L229)

### L235 unitriGroup_dual_row

Suppose $s\in Q_j$ and $a<j$. The inverse $s^{-1}$ is also in $Q_j$, giving $s^{-1}e_a=e_a+\sum_{b<a}c_be_b$. Preservation of the form gives

$$
(s e_k)_{e_a^*}
=h(e_a,s e_k)
=h(s^{-1}e_a,e_k).
$$

The extra $e_b$ terms only pair with the corresponding $e_b^*$. Thus row $e_a^*$ agrees with the identity away from earlier dual columns. [Lean source · From the ordinary columns of the inverse to the dual rows](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=238#L233)

### L240 unitriGroup_mulVec_dual

By the preceding result the difference from the identity in row $e_a^*$ is supported on earlier $e_b^*$ columns. If the vector coordinates there vanish, the difference contributes zero, so $(sv)_{e_a^*}=v_{e_a^*}$. [Lean source · Dropping the earlier dual columns in matrix-vector multiplication](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean&view=source&end=242#L240)
