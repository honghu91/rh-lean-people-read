# Standard charts of projective space and equations for equality of points

### L20 projSpace

For a $k$-algebra $A$, take vectors whose coordinates generate the unit ideal and quotient by scalar multiplication by $A^\times$. An algebra map $\phi:A\to B$ acts coordinatewise. A combination of the coordinates equal to $1$ maps to $1$, so the image vector is again eligible as a representative. If $w=uv$ with $u$ a unit, then $\phi(w)=\phi(u)\phi(v)$ and $\phi(u)$ is a unit, so the map descends to the quotient. Check identities and composition coordinatewise on representatives. [Lean source · construction](/?file=src%2FLib%2FCohomology%2FPointClass%2FLocusEquations.lean&view=source&end=22#L20)

### L26 projSpace.exists_isUnit_of_span_eq_top

If every $v_i$ is a nonunit, all of them lie in the maximal ideal of the local ring $A$. The ideal they generate is then contained in a proper ideal, contradicting that it is the unit ideal. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FPointClass%2FLocusEquations.lean&view=source&end=27#L26)

### L31 projSpace.mk

Use the vector $v$ and its witness $h$ that the coordinates generate the unit ideal as a representative. Take its orbit under unit scalars. [Lean source · definition](/?file=src%2FLib%2FCohomology%2FPointClass%2FLocusEquations.lean&view=source&end=32#L31)

### L34 projSpace.mk_eq_mk_iff_exists_unit

By the equivalence relation defining the orbit quotient, two classes agree precisely when a unit scalar sends one representative to the other. Inverting the unit if needed allows the direction $uv=w$. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FPointClass%2FLocusEquations.lean&view=source&end=35#L34)

### L37 projSpace.mk_eq_mk_iff_cross_mul

If $w=uv$, commutativity gives $v_a w_b=w_a v_b$. Conversely assume all these equalities. Since the coordinates of $v$ generate the unit ideal, choose $a_i$ with $\sum_i a_i v_i=1$. Multiply $v_iw_j=w_iv_j$ by $a_i$ and sum over $i$ to get $w_j=cv_j$, where $c=\sum_i a_iw_i$. Every $w_j$ belongs to $(c)$ and the coordinates generate the unit ideal, so $c$ is a unit. By L34 the representatives give the same projective point. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FPointClass%2FLocusEquations.lean&view=source&end=41#L37)

### L45 projSpace.affinePoint

Insert $1$ in position $i$ of $v$, keeping the other entries of $v$ in order. The new vector has a unit coordinate, so by `span_eq_top_of_isUnit` its projective class is defined. [Lean source · construction](/?file=src%2FLib%2FCohomology%2FPointClass%2FLocusEquations.lean&view=source&end=46#L45)

### L48 projSpace.mk_mem_stdChart_iff

Every point in the standard chart comes from evaluating the polynomial ring, with coordinate $i$ of its representative equal to $1$. If it equals $[v]$, L34 gives scaling by a unit, so $v_i$ is a unit. Conversely, if $v_i=u\in A^\times$, send the polynomial variables to the coordinates of $u^{-1}v$ outside position $i$. The inserted coordinate is $(u^{-1}v)_i=1$, so the point obtained by evaluation equals $[v]$. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FPointClass%2FLocusEquations.lean&view=source&end=51#L48)

### L55 projSpace.exists_eq_single_of_mul_eq_zero

Let $k$ be a field of characteristic zero and $A$ a local $k$-algebra. Assume the coordinates of each of $v,w$ generate the unit ideal, and $(w_1-iw_0)v_i=0$ for every $i$. By L26 choose a unit coordinate $v_j$. Set $i=j$ in the equality and cancel $v_j$ to get $w_1=jw_0$. The coordinates of $w$ generate the unit ideal, so $w_0$ is a unit. Cancel it in the original equations to get $(j-i)v_i=0$. If $v_i\ne0$, a nonzero scalar in $k$ acts invertibly, so $j-i$ is zero in $k$. Characteristic zero gives $i=j$. Thus $\sum_i v_i=v_j$ and $w_0\sum_i v_i$ is a unit. The vectors $v$ and $w$ are unit multiples of the vector with only coordinate $j$ equal to $1$ and of $(1,j)$, respectively. These give the required projective pair. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FPointClass%2FLocusEquations.lean&view=source&end=64#L55)

### L70 projSpace.stdChart

Use the polynomial ring in $d$ variables. The chart is the point with coordinate $i$ equal to $1$ and the other coordinates equal to the variables. The ring map witnessing the étale condition is the identity. When two evaluations of the variables give the same point, apply L37 to the pair consisting of coordinate $i$ and each other coordinate. This proves equality of the evaluations coordinatewise. For any representative $v$, L48 says the inverse image of the chart is the locus where $v_i$ is a unit. The principal ideal $(v_i)$ defines that open locus. [Lean source · construction](/?file=src%2FLib%2FCohomology%2FPointClass%2FLocusEquations.lean&view=source&end=73#L70)

### L75 projSpace.hasAtlas

A field-valued point has a coordinate which is nonzero, hence a unit, by L26. The point is in the corresponding standard chart by L48. The charts are indexed by the finite set $\mathrm{Fin}(d+1)$. For two points over any algebra choose representatives $v,w$ and use all the differences $v_aw_b-w_av_b$ to generate an ideal. Subsequent evaluation kills this ideal precisely when all those differences vanish, which by L37 means the points agree. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FPointClass%2FLocusEquations.lean&view=source&end=79#L75)

### L83 projSpace.lineProductMap

For representatives $v,w$ use first coordinate $w_0\sum_i v_i$ and remaining coordinates $(w_1-iw_0)v_i$. By the field-valued criterion, it suffices for generation of the unit ideal of $A$ that no evaluation in a field kills all the coordinates. Over a field, if all the remaining coordinates vanish, L55 makes the first a unit. Scaling either representative by a unit scales the whole new vector by that unit, so its projective class is unchanged. Finite sums, multiplication, and scalars from $k$ commute with algebra maps, giving naturality. [Detecting the unit ideal by maps to fields](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FOpenSubfunctors.lean#l100-map_eq_top_iff_fields) · [Lean source · construction](/?file=src%2FLib%2FCohomology%2FPointClass%2FLocusEquations.lean&view=source&end=89#L83)

### L93 eq_comp_structureMap_of_ker_le

For $r\in R$, the element $r-\zeta(r)1$ lies in $\ker\zeta$ and hence in $\ker\phi$. Since $\phi$ preserves scalars, $\phi(r)$ is the image of $\zeta(r)$ under the structure map. This holds for every $r$, giving the equality of ring maps. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FPointClass%2FLocusEquations.lean&view=source&end=94#L93)

### L98 CutsOutLocus

For every $k$-algebra $C$ and map $\alpha:R\to C$, the condition is that $\alpha$ kill the ideal generated by the $f_i$ exactly when the image of $x$ under $\alpha$ satisfies $P$. [Lean source · definition](/?file=src%2FLib%2FCohomology%2FPointClass%2FLocusEquations.lean&view=source&end=99#L98)

### L101 mem_offPoints_iff

If $x\in\mathrm{offPoints}(s)(K)$, test the condition on the identity $K\to K$ to see that $x$ is not the image of a point of $s$. Conversely suppose no $z\in s$ has structure image equal to $x$. Then $x$ differs over the field $K$ from the structure image of every $z$ under consideration. By separatedness and `mem_offDiagonal_of_ne`, they remain distinct under any further map to a field. Structure maps commute with these further maps, so the resulting point from $x$ is still outside the images of $s$. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FPointClass%2FLocusEquations.lean&view=source&end=103#L101)

### L105 CutsOutLocus.preimage_fieldLocus_not

Take a test point $\alpha:R\to A$ and write $I=(g_i)_i$. The left-hand condition says that for every map $\psi:A\to K$ into a field, $\psi\alpha(x)$ fails $P$. By the cutting-out property, this is equivalent to there being no such $\psi$ killing the extended ideal of $I$ in $A$. By `map_eq_top_iff_fields`, this is exactly the condition that $\alpha(g_i)$ generate the unit ideal of $A$, which is the right-hand condition. [Lean source · proof](/?file=src%2FLib%2FCohomology%2FPointClass%2FLocusEquations.lean&view=source&end=107#L105)
