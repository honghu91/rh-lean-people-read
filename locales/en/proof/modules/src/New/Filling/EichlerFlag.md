# Eichler lattices, links, and the layered sieve system

Write $V=A\oplus(X_0\oplus Ez)\oplus A^*$, where $A,A^*$ come from the hyperbolic pairs $e_a,e_a^*$ and the Hermitian square of $z$ is $-N$. A change of lattice basis gives the middle Gram matrix. The layered kernels and frame-preserving Eichler maps are used in the sieve. [The lattice form and subsequent definitions](#l17-latmiddlegram)

## The special lattice basis and the link

### L17 latMiddleGram

Keep the ordinary unit directions of $X_0$ and use the Gram block $\begin{pmatrix}0&-1\\-1&-N\end{pmatrix}$ for the designated direction and $z$. The designated direction is isotropic, its pairing with $z$ is $-1$, and the self-pairing of $z$ is $-N$. [Lean source · Defining the middle Gram matrix](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=19#L15)

### L29 middleBaseChange

Let $x_{k_0}$ be the designated standard basis vector of $X_0$. Take a unit $p$ and let $v=x_{k_0}/\bar p+z/(p\bar p)$, so that $x_{k_0}=\bar p\,v-p^{-1}z$. The ordinary $X_0$ vectors stay as they are. Thus the ordinary columns expressing the old basis in the new one are unit columns, and the designated column has coefficient $\bar p$ on $v$ and $-p^{-1}$ on $z$. [Lean source · Expressing the basis of $X_0$ in the middle lattice basis](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=29#L27)

### L33 besselLatticeBasis

Leave the ordinary $X_0$ vectors, $z$, and the hyperbolic basis vectors unchanged, and replace $x_{k_0}$ by $v=x_{k_0}/\bar p+z/(p\bar p)$. Since $\bar p$ is a unit, the formula $x_{k_0}=\bar p\,v-p^{-1}z$ gives the special column of the inverse change of basis. All other columns of the inverse are the original unit columns. The change of basis is therefore invertible. [Lean source · Giving the lattice basis matrix and its inverse](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=37#L31)

### L43 frameDisc

Let $D_o$ be the leading minor obtained by deleting the last row and column, and let $D_{o+1}=\det Z$. Define $\mathrm{frameDisc}(Z)=D_{o+1}\overline{D_{o+1}}-N^2D_o\overline{D_o}$. On the big cell the last coordinate $p_o=D_{o+1}/D_o$ writes this expression as $(p_o\bar p_o-N^2)D_o\overline{D_o}$. [Lean source · Defining the discriminant by two leading minors](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=43#L41)

### L45 gram_besselLatticeBasis

If $p\bar p=N$, the new lattice vector $v=x_{k_0}/\bar p+z/N$ satisfies

$$
h(v,v)=1/N-N/N^2=0,\qquad h(v,z)=-1 .
$$

This vector is orthogonal to the other $X_0$ coordinates and all the hyperbolic vectors. Pairings between the vectors that were kept retain their old values. Thus the new Gram matrix consists of the special block on $v,z$ and the other original blocks, giving the full lattice Gram matrix associated with $\mathrm{latMiddleGram}$. [Lean source · Computing the Gram pairings of the special column](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=48#L45)

### L52 framePair

Let $F$ be the frame matrix with columns $(e_0,\ldots,e_{o-1},z)$. For a given $\gamma$, place the columns $F,\gamma F$ side by side to obtain the frame-pair matrix. [Lean source · Putting the original frame and its image side by side](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source#L52)

### L55 isotropicFramePair

Remove the last column from each frame, leaving the columns $e_a$ and $\gamma e_a$. Each of the two resulting frames consists of isotropic vectors. [Lean source · Selecting the two isotropic frames](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source#L55)

### L59 linkMatrix

For a vector $v$, the link matrix extracts the middle blocks of that vector and of $\gamma^{-1}v$, giving $(v_{X_0\oplus Ez},(\gamma^{-1}v)_{X_0\oplus Ez})$. The top rows are the middle rows of the identity and the bottom rows are the middle rows of $\gamma^{-1}$. [Lean source · Forming the link matrix from two middle-block projections](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=59#L57)

### L63 link

First take the submodule orthogonal to all $e_a$ and $\gamma e_a$, namely the kernel of the conjugate transpose of the isotropic frame pair multiplied by the Gram matrix. Apply the link matrix to this kernel to obtain the image submodule of middle-coordinate pairs. [Lean source · Taking the image of the orthogonality kernel under the link matrix](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=63#L61) · [Equivalent coordinate description of the link](/proof/notes?file=src%2FNew%2FFilling%2FStableCells.lean#l28-mem_link)

## Layered integration of the sieve kernels

### L68 dampedPower

Define $\ell_K(r)=r^K(\min(1,r))^6$. For positive $r$, this equals $r^K$ when $r\ge1$, and $r^{K+6}$ when $0<r\le1$. [Lean source · Definition of the damped power](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=68#L67)

### L72 headWeight

Take the first $i$ partial products $D_l=p_0\cdots p_l$ of $p$. The head weight at the infinite place is the product of the damped powers of $|D_l|^{-1}$. Each $p_j$ is a unit, so every $D_l\ne0$. [Lean source · Applying the damped power to reciprocals of the partial product moduli](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=72#L70)

### L81 SieveSystem

Over a measured ring $C$, fix coordinate maps $u$ and $\iota$ in the two directions, a function $\psi$ with $\psi(0)=1$, level weights $\Lambda_i$, frequency weight $\beta$, and bottom bound $E$. For $i\le n$, replace the coordinate of index $i$ in both $p,q$ by $u(c)$, multiply the resulting $J_{i+1}$ by $\psi(\xi c)$, and integrate in $c$. The integrand must be integrable. For $\xi=0$, the integral equals $J_i(p,q)$. If $\xi$ is a unit, the modulus of the integral is bounded by $\beta(\xi)\Lambda_i(p)\Lambda_i(q)$. The top form $J_{n+1}$ is continuous and gives a positive semidefinite matrix on each finite family sharing coordinate $n$. Also require $|J_0(p,q)|\le E$, and, when $i<n$ and $\xi=\iota(p_i)-\iota(q_i)$ is a unit, require $|J_{i+1}(p,q)|\le\beta(\xi)\Lambda_{i+1}(p)\Lambda_{i+1}(q)$. [Lean source · Recursion, positivity, and bounds of a sieve system](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=91#L78)

### L96 SieveSystem.pi

Take finitely many complex-place sieve systems and one sieve system on a ring $C$ whose measure is $\sigma$-finite. They have the same number of levels, and the complex places share the reverse coordinate map and head weights. Multiply the forms $J_i$, characters, bottom constants, and weights factor by factor. Update the coordinates factor by factor as well. Each integrand factors, so integrability in the individual factors and Fubini give the product of the factor integrals. At zero frequency this gives the recursion. At a unit frequency each component is a unit, and multiplying the separate modulus bounds yields the product bound. The off-diagonal condition likewise follows by applying the unit difference condition in each factor. [Lean source · Factoring the integrals and estimates after simultaneous coordinate updates](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=107#L93)

On a finite family sharing coordinate $n$, the top matrix is the entrywise product of the positive semidefinite matrices in the factors. Write each factor as a Gram matrix of vectors. Their entrywise product is the Gram matrix of the corresponding tensor product vectors, hence positive semidefinite. The continuity and bottom bound follow from continuity of finite products and multiplicativity of the modulus. [Lean source · Preservation of positive semidefiniteness by entrywise multiplication](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=112#L108)

[Lean source](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=112#L96)

### L116 SieveSystem.step_sum

Let $i\le n$ and take a finite family $a_p$. Replace coordinate $i$ of each $a_p$ by $u(c)$ and sum the resulting $J_{i+1}$ over $(p,q)$, calling the sum $F(c)$. At zero frequency, $\psi(0)=1$ and linearity of finite sums show that $F$ is integrable and its integral is the corresponding sum of $J_i$. For unit frequency $\xi$, exchange the sum and integral, and use the triangle inequality to bound the modulus by

$$
\sum_{p,q}\beta(\xi)\Lambda_i(a_p)\Lambda_i(a_q)
=\beta(\xi)\left(\sum_p\Lambda_i(a_p)\right)^2.
$$

[Lean source · Summing integrable terms and factoring the double sum](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=120#L114)

### L125 SieveSystem.nonneg_and_lowerSemicontinuous

Let $C$ have a first-countable topology and suppose that for each $x$ the finite family $b_p(x)$ shares a coordinate of index $i\le n$. We prove that the double sum of $J_{i+1}$ on this family is nonnegative real, and lower semicontinuous at points where all $b_p$ are continuous. Induct down from $i=n$. The top matrix $(J_{n+1}(b_p(x),b_q(x)))_{p,q}$ is positive semidefinite. Its quadratic form on the all-ones vector gives the double sum as a nonnegative real number. At a point where the $b_p$ are continuous, joint continuity of the top form and finite summation give continuity of the sum and hence lower semicontinuity. [Lean source · Evaluating the top positive semidefinite matrix at the all-ones vector](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=139#L137)

If $i<n$, the zero-frequency formula writes the sum of $J_{i+1}$ as the integral of the sum of $J_{i+2}$ after the shared update $u(c)$. For each $c$, the new family shares coordinate $i+1$, so induction gives nonnegativity of the integrand. If all $b_p$ are continuous at the point under consideration, the update with fixed $c$ preserves continuity there. Induction then gives lower semicontinuity of these integrands. Fatou's lemma shows that the lower limit of the integral is at least its value at the point, which gives lower semicontinuity at the next level. [Lean source · Descending through the levels and applying Fatou's lemma to the integrals](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=136#L125)

[Lean source](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=139#L125)

### L145 finHeadWeight

For each partial product $D_l=p_0\cdots p_l$, if $D_l$ belongs to the integer subring $R$, take the generalized index $[R:D_lR]$ to the power $K/2$. The head weight at the finite places is the product of the first $i$ such factors. If any of those $D_l$ is nonintegral, its factor is defined to be zero. [Lean source · Restricting the finite head weight to integral partial products](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=146#L143)

## Simple roots of the unipotent transformations

### L148 isUnimodular_latMiddleGram

If $N\in R$ and is fixed by conjugation, the special Gram block $\begin{pmatrix}0&-1\\-1&-N\end{pmatrix}$ has inverse $\begin{pmatrix}N&-1\\-1&0\end{pmatrix}$. Both are integral and the original block is Hermitian. The other unit directions are unimodular, so the middle Gram matrix is unimodular over $R$. [Lean source · Constructing the integral inverse and checking the Hermitian condition](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=150#L148)

### L152 frameImage_one_mulVec

Multiply the standard frame $F=(e_a,z)$ by a coefficient vector. Its first $o$ entries give the coordinates on $A$ and its final entry gives the coordinate on $z$. All components in $X_0$ and $A^*$ vanish. [Lean source · Expanding frame coefficients in the full space](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=153#L152)

### L155 frameImage_mulVec

The columns of $\mathrm{frameImage}(\gamma)$ are the images of the standard frame columns under $\gamma$, so its matrix is $\gamma F$. Applying it to a coefficient vector first forms the linear combination of frame vectors and then applies $\gamma$. [Lean source · Compatibility of matrix multiplication with frame inclusion](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=156#L155)

### L158 exists_star_vecMul_eq

For an arbitrary row $l$, take $v$ to be the conjugate transpose of $lJ^{-1}$. Since $J$ is invertible, $v^*J=(lJ^{-1})J=l$. Thus every row functional is the Hermitian pairing with a vector. [Lean source · Constructing the pairing vector using $J^{-1}$](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=159#L158)

### L165 exists_mem_besselU_eq_eichlerMap

Let $m=h(v,\cdot)$ and $x=r\sum_b j_b f_b$, where $j_b=0$ for $b\ge a$ and $m(f_b)=0$ for $b<a$. Thus $x$ lies in the first $a$ isotropic directions and satisfies $h(x,x)=0$ and $h(v,x)=0$. Let $\varsigma=\tau h(v,v)$ with $\tau+\bar\tau=1$, so $\varsigma+\bar\varsigma=h(v,v)$. The Eichler isometry lemma gives the unitary matrix

$$
u=I+x\,m-(v+\varsigma x)\,h(x,\cdot).
$$

[Conditions for the Eichler map to be an isometry](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FEichlerMaps.lean#l29-exists_unitary_eq_eichlermap) · [Lean source · Checking isotropy, orthogonality, and the trace condition](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=170#L165)

In $x\,m$, nonzero entries have row levels below $a$ and column levels at least $a$. In $(v+\varsigma x)h(x,\cdot)$, the nonzero columns correspond to $e_b^*$ with $b<a$. From $m(e_b)=0$, the coordinates of $v$ in these dual directions vanish, so all remaining nonzero row levels are strictly below the corresponding column levels. Both terms are strictly upper triangular for the grading, which gives $u\in\mathcal U$. For the simple-root sum, the latter term vanishes on the frame columns and the former has entry $rj_b m(f_{b+1})$ at $(f_b,f_{b+1})$. The simple-root sum is therefore $r\sum_{b<o}j_b m(f_{b+1})$. [Lean source · Checking unipotence and computing the simple-root sum entry by entry](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=175#L169)

[Lean source](/?file=src%2FNew%2FFilling%2FEichlerFlag.lean&view=source&end=175#L165)
