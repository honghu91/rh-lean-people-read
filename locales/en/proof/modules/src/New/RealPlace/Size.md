# Matrix sizes for the hyperbolic filtration

Let $\varrho$ be the number of hyperbolic planes, $n=\varrho+1$, and $k=\dim X_0$. Write $e_a,e_a^*$ for the $a$th pair of hyperbolic basis vectors. The floor of both is $a$, while the grading orders the original isotropic directions before the dual ones. [Definition of the hyperbolic floor](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean#l17-floorof)

### L15 Size

The size is specified by subsets $B_i$ of the base ring. Every level contains $0,1$ and is closed under negation and conjugation. Products add the level indices. A sum of at most $\mathfrak s.r+1$ terms from one level increases the level by at most one. The Gram matrix and its inverse have all entries in $B_1$. [Lean source · The five conditions defining a size](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=22#L13)

### L29 weylRatio

For two sets of Weyl parameters $p,q$, take the group element $w_q^{-1}w_p$, using the same length $j$ for both. [Lean source · Ratio of Weyl elements](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=29#L27)

### L31 coe_weylRatio

Both Weyl elements exchange the basis directions in the first $\min(j,\varrho)$ hyperbolic pairs. Applying one and then the inverse of the other returns each basis direction to itself. The resulting diagonal scalars are $p_a/q_a$ on $e_a$, $\overline{q_a/p_a}$ on $e_a^*$, and $1$ on all other directions. [Lean source · Computing the diagonal entries pair by pair](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=34#L31)

### L36 weylRatio_inv

The inverse of the product is $(w_q^{-1}w_p)^{-1}=w_p^{-1}w_q$, which exchanges the two parameter sets. [Lean source · Taking the inverse](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source#L36)

### L41 card_succ_le_floorOf

Let $a<\varrho$. The indices of floor at least $a+1$ retain the $k+1$ basis directions of the middle block and both directions in each of the remaining $\varrho-(a+1)$ hyperbolic pairs. Their total is $k+1+2(\varrho-a-1)$. [Lean source · Counting the middle block and the remaining hyperbolic pairs](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=42#L38)

### L47 Size.vecsOfSize

A vector has size $i$ when every coordinate belongs to $B_i$. [Lean source · Entrywise size of a vector](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=47#L46)

### L50 Size.HasMatSize

A matrix has size $i$ when every entry belongs to $B_i$. [Lean source · Entrywise size of a matrix](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=50#L49)

### L54 Size.IsHead

For a sequence of units $p$, write $D_l=\prod_{a<l}p_a$. The sequence satisfies the head condition of length $j$ if $D_l^{-1}\in B_1$ for every $0\le l\le j$. [Lean source · Condition on inverses of the initial products](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=54#L52)

### L59 Size.IsHead.star_head

Conjugation commutes with finite products and inversion of units. The conjugate of every $D_l^{-1}$ still belongs to $B_1$, so the conjugated sequence satisfies the same head condition. [Lean source · Moving conjugation inside the product](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source#L59)

### L61 Size.mem_ofSize_mono

If $i\le j$, multiply any $x\in B_i$ by $1$ regarded as an element of $B_{j-i}$ to get $x\in B_j$. [Lean source · Enlarging the size by multiplying by $1$](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=62#L61)

### L64 Size.sub_mem_ofSize

For $x,y\in B_i$ we also have $-y\in B_i$. The two-term sum $x+(-y)$ then gives $x-y\in B_{i+1}$. [Lean source · Negation followed by the size bound for a two-term sum](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=65#L64)

### L67 Size.HasMatSize.mono

Use $B_i\subseteq B_j$ at each matrix entry to enlarge the size bound from $i$ to $j$. [Lean source · Applying the inclusion to every entry](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=68#L67)

### L70 Size.HasMatSize.one

Every identity matrix entry is $0$ or $1$, so the identity has every size. [Lean source · Entrywise bound for the identity matrix](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source#L70)

### L72 Size.HasMatSize.sub

Subtracting matrices of size $i$ and applying the scalar subtraction bound entry by entry gives size $i+1$. [Lean source · Matrix subtraction raises the size by one](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=73#L72)

### L75 Size.dotProduct_mem_ofSize

Suppose every coordinate of $v$ has size $j$ and $w_a$ has size $i$ wherever $v_a\ne0$. Each product $w_av_a$ belongs to $B_{i+j}$, including at zero coordinates. Summing over the basis directions raises the size by at most one, so the dot product belongs to $B_{i+j+1}$. [Lean source · Using the bound at nonzero coordinates](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=77#L75)

### L79 Size.HasMatSize.mulVec

Each coordinate of a matrix-vector product is the dot product of one row with the vector. Applying the preceding bound to each row gives size $i+j+1$. [Lean source · Computing a matrix-vector product row by row](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=80#L79)

### L82 Size.HasMatSize.mul

Each column of a matrix product is the left matrix applied to a column of the right matrix. The size is therefore $i+j+1$. [Lean source · Applying the matrix-vector bound to each column](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=83#L82)

### L85 Size.det_mem_ofSize

Let the order satisfy $j\le\varrho$ and let the matrix have size $7$. Induct on $j$. The empty determinant is $1$, of size $0$. At positive order expand along the first row. Each term is a product of an entry of size $7$ and a minor of size $8(j-1)$, and negation leaves the size unchanged. Summation raises the size by one more level, giving size $8j$ for the determinant. [Lean source · Expansion along the first row and induction](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=88#L85)

### L92 Size.adjoint_apply_mem_ofSize

Suppose $JX=Y^*J$. In column $b$ of $(Y^*J)$, only the rows $Y_{k,\cdot}$ with $J_{kb}\ne0$ contribute. Those rows have size $i$, and the entries of $J$ have size $1$, so the column has size at most $i+2$. Multiplying by $J^{-1}$ of size $1$ raises it by at most $2$, giving size $i+4$ for $X_{ab}$. [Lean source · Size increases from the two Gram matrix multiplications](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=97#L90)

### L99 Size.HasMatSize.inv

A unitary element $x$ satisfies $Jx^{-1}=x^*J$. If every row of $x$ has size $i$, the adjoint bound gives size $i+4$ for $x^{-1}$. [Lean source · Expressing the unitary inverse using the adjoint](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=101#L99)

### L103 Size.row_mem_ofSize_of_dual_frame

Fix a row of $X$. Initially the entries of size $d$ are in columns of floor at least $j$ and in all nondual columns. For each dual column with index $a<j$, we have a vector $w$ of size $c$ such that $Xw$ has size $d$. The coordinates of $w$ on $e_b^*$ for $b\le a$ are all zero except for the coordinate $1$ on $e_a^*$. Suppose $i$ back-substitution steps in descending order have bounded the known columns by size $D_i=d+(c+3)i$. For the next column $k=e_a^*$, the vector $w-e_k$ can be nonzero only in columns already controlled. [Lean source · Selecting the next dual column in descending order](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=110#L103)

The vector $w-e_k$ has size $c+1$, so its dot product with the row has size $D_i+c+2$. Use the equality

$$
X_{mk}=(Xw)_m-\bigl(X(w-e_k)\bigr)_m
$$

The term $(Xw)_m$ has size $d$. Subtraction gives the new bound $D_i+c+3$, which also bounds the previously controlled columns. This proves the induction. [Lean source · Back-substituting and increasing the size by $c+3$](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=110#L106)

### L115 Size.hasMatSize_one_sub_inv

Let $u\in\mathcal N_{<j}$ and let $r$ be a self-conjugate unit of size $1$. Put $Z=r^{-1}(I-u)$ and $Y=r^{-1}(I-u^{-1})$. The unitary identity gives $JY=Z^*J$. For each dual index $a<j$, assume that a vector $w$ satisfies the previous coordinate conditions and that $w,Zw$ both have size $c$. Compress the grading of all indices with floor at least $j$ to $\varrho$. An initial column $k$ of the back-substitution has compressed grading at most $\varrho$. If $J_{tk}\ne0$, row $t$ has compressed grading at least $\varrho$, because the Gram matrix pairs a hyperbolic direction with its dual or pairs within the compressed middle block. The unipotent triangular condition makes these rows of $Z$ zero on the initial columns. Row back-substitution bounds those entire rows by size $c+(c+3)j$, and the Gram adjoint bound then gives size $c+4+(c+3)j$ for the initial columns of $Y$. [Triangular condition in the compressed grading](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean#l93-mem_unipotentbelow) · [Lean source · Triangular zeros, row back-substitution, and the Gram adjoint](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=125#L119)

Use $w'=uw=w-rZw$. Since $r$ has size $1$, this vector has size $c+2$. The triangular shape of the unipotent dual rows preserves the required initial coordinates, and $Yw'=-Zw$ has size $c$. Back-substitute in $Y$ for $j$ more steps, increasing the size by $(c+2)+3$ each time, to obtain size $c+4+(2c+8)j$. [The unipotent action preserves the first nonzero dual coordinate](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean#l240-unitrigroup_mulvec_dual) · [Lean source · Using $uw$ to back-substitute in the difference for the inverse](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=125#L112)

### L133 Size.minor_mul_dual_mem_ofSize

Let $a<j\le\varrho$ and let $s,\eta$ be in the triangular group at level $j$. Take $K_1=sg$ and $K_2=\eta w_p^{-1}g$ of size $1$. Then $K_1K_2^{-1}=s w_p\eta^{-1}$ has size $1+(1+4)+1=7$. Take the first $a+1$ original hyperbolic columns, and the first $a$ dual rows followed by the given row $i$. The action of $\eta^{-1}$ on the submodule spanned by these original columns is triangular with determinant one, so it can be removed from the selected determinant. [Lean source · Constructing the minor from two points of size one](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=143#L131)

The element $w_p$ sends each original column $e_b$ to $p_be_b^*$. In the first $a$ dual rows of $s$, the dual row condition gives a triangular block with diagonal $1$, and the last diagonal entry is $s_{i,e_a^*}$. Thus the selected minor equals $D_{a+1}s_{i,e_a^*}$. The determinant size estimate gives $8(a+1)\le9n$. [Lean source · The triangular determinant and the dual column](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=146#L140)

[Lean source](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=146#L133)

### L150 Size.minors_mem_ofSize

The product $D_0=1$ already has the claimed bound. For $D_l$ with $l>0$, choose $a=l-1$ and $i=e_a^*$. The diagonal entry on this dual row is $1$, so the preceding minor bound gives size $9n$ for $D_l$ itself. [Lean source · Extracting the initial product from a dual diagonal entry](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=154#L148)

### L158 Size.head_entries_mem_ofSize

The head condition gives size $1$ for $D_a^{-1},D_{a+1}^{-1}$. From $p_a=D_{a+1}D_a^{-1}$ and $p_a^{-1}=D_aD_{a+1}^{-1}$, both parameters have size $9n+1\le10n$. Similarly multiply the bound for the weighted column by $D_{a+1}^{-1}$ to see that each entry of $s e_a^*$ has size $10n$. [Lean source · Removing the initial products and bounding the three types of entries](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=164#L156)

### L168 Size.hasMatSize_of_isHead

Assume further that $s\in\mathcal N_{<j}$ and the parameters satisfy the head condition. In the back-substitution lemma for the inverse difference choose $r=1$ and $w=e_a^*$. The bound on the dual column gives size $10n$ for $sw$, so both $w$ and $(I-s)w$ have size at most $c=10n+1$. Back-substitution gives size $c+4+(2c+8)j$ for $I-s^{-1}$. Subtract this from the identity and multiply by $sg$ of size $1$. This gives size at most $c+7+(2c+8)j\le60n^2$ for $g=s^{-1}(sg)$, using $j\le\varrho=n-1$. [Lean source · Removing the left unipotent element by back-substitution](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=174#L166)

The nontrivial entries of $w_p^{-1}$ are $p_a$ or $p_a^{-1}$ or their conjugates, of size at most $10n$. Multiplication by $g$ gives size at most $60n^2+10n+1\le99n^2$. [Lean source · Multiplying $g$ by the Weyl element](/?file=src%2FNew%2FRealPlace%2FSize.lean&view=source&end=174#L168)
