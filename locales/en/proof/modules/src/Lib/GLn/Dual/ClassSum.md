# Cartan products on complementary blocks and weighted class sums

Embed vectors of the two weights in complementary coordinate blocks. First show that their tensor lies in the image of the mixed Cartan embedding. Then recover the product by applying an integral left inverse. In a class sum, each double coset representative has weight equal to the reciprocal of the order of its stabilizer. [Mixed Cartan embedding](/proof/notes?file=src%2FLib%2FGLn%2FDual%2FMixedCartan.lean#l34-nonempty_mixedcartanembedding) · [Class integrals and weighted class sums](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l86-classintegral_eq_classsum)

### L20 map_intCast_mul_mulVec

The coefficient homomorphism from the integers to the commutative ring $R$ preserves the finite sums and products in matrix multiplication. Thus $\overline{AB}=\bar A\bar B$. Apply this identity to $v$ and use associativity of matrix and vector multiplication to obtain $\overline{AB}v=\bar A(\bar Bv)$. [Lean source · Proof](/?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean&view=source&end=21#L19)

### L23 leftInv_mulVec_mixedCartan

Write $M$ for the mixed embedding and $L$ for its chosen integral left inverse. Since $LM=I$, L20 gives $L(Mv)=v$ after mapping the entries to any commutative ring. [Lean source · Proof](/?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean&view=source&end=24#L23)

### L26 norm_schur_mulVec_le

Let $K$ be an ultrametric normed field. Assume every entry of the family of rectangular matrices $A$ has norm at most $1$ and the source and target ranks fit the shape. Regard $A$ as a family over the valuation ring and form its Schur matrix there. Schur matrices commute with change of coefficients, so the entries still lie in the unit ball when mapped back to $K$. The ultrametric matrix bound gives $\|S(A)v\|_\infty\le\|v\|_\infty$. [Ultrametric matrix bound](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSubmersionZero.lean#l23-norm_mulvec_le) · [Lean source · Proof](/?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean&view=source&end=28#L26)

### L32 HasColumnsBelow

For the smaller coordinate block $N$ and larger block $n$, require $|N|\le |n|$. Column multiplicities vanish at heights strictly between the two ranks, and the extra determinant exponent of rectangular Schur substitution is zero. Together these conditions rule out columns at heights $|N|\le h<|n|$. [Lean source · Definition](/?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean&view=source&end=33#L30)

### L37 cartanProduct

Let $\varepsilon:N\sqcup m\simeq n$ identify the two complementary blocks and let $g$ be a family of invertible square matrices. Apply the rectangular Schur maps using the $N$-block columns of $g$ and the $m$-block columns of $g^{-\mathsf T}$ respectively. Take the tensor product of the outputs and apply the integral left inverse of the mixed Cartan matrix. This gives $\mathrm{cartanProduct}_g(y,\eta)$, which is linear in each input for fixed $g$. [Lean source · Definition](/?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean&view=source&end=40#L35)

### L42 HasColumnsBelow.schur_mul_schur

The rectangular Schur right multiplication formula relates $S(A)S(B)$ to $S(AB)$ with an extra power of the determinant of $B$ in general. The condition $\mathrm{HasColumnsBelow}$ sets that exponent to zero, giving $S(A)S(B)=S(AB)$. [Rectangular right multiplication formula](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean#l168-schur_mul_right) · [Lean source · Proof](/?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean&view=source&end=44#L42)

### L52 map_cartanProduct

At $g=I$ the rectangular matrices are integral coordinate inclusions specified by $\varepsilon$. Schur substitution, tensor product and the integral left inverse all commute with a coefficient homomorphism $f:\mathbb C\to K$. Applying $f$ term by term gives $f(\mathrm{cartanProduct}_I(y,\eta))=\mathrm{cartanProduct}_I(f(y),f(\eta))$, where $f$ acts coordinatewise on each vector. [Lean source · Proof](/?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean&view=source&end=54#L51)

### L56 mixedCartan_mulVec_cartanProduct

Assume both shapes satisfy their respective $\mathrm{HasColumnsBelow}$ conditions. Write $i_N,i_m$ for the column inclusions and $M$ for the mixed Cartan matrix. We want the tensor $S_{\kappa_+}(i_N)y\otimes S_{\kappa_-}(i_m)\eta$ to lie in the image of $M$. The tensor is separately linear in $y,\eta$. Since the orbits of the fixed evaluation vectors span the two factors, it suffices to take $y=S_{\kappa_+}(u)v_N$ and $\eta=S_{\kappa_-}(w)v_m$ with invertible $u,w$ and fixed evaluation vectors $v_N,v_m$. [Spanning by cyclic evaluation vectors](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean#l30-polyrepext_schur_weyleval) · [Lean source · Reduction to cyclic vectors](/?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean&view=source&end=61#L56)

Choose a permutation matrix $p$ taking the first $|N|$ positions in order to the $N$ block and the remaining positions in reverse order to the $m$ block. Set $g=\operatorname{diag}(u,w^{-\mathsf T})p$. Then $g^{-\mathsf T}=\operatorname{diag}(u^{-\mathsf T},w)p$. Under $M$, the fixed evaluation vector for the larger weight becomes the tensor of the standard evaluation in the first factor and the reversed evaluation in the second. Apply $S_{\kappa_+}(g)$ and $S_{\kappa_-}(g^{-\mathsf T})$ to the factors. The columns used in the two evaluations now lie in the $N$ and $m$ blocks, in the orders required by $v_N,v_m$. The rectangular Schur actions have zero extra determinant exponents, so the result is the desired tensor. Equivariance of the mixed embedding keeps it in the image of $M$. On that image, applying the integral left inverse followed by $M$ recovers the input. Thus

$$
M\,\mathrm{cartanProduct}_I(y,\eta)=S_{\kappa_+}(i_N)y\otimes S_{\kappa_-}(i_m)\eta .
$$

[Lean source · Construct the complementary columns and recover the tensor](/?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean&view=source&end=70#L62)

[Lean source](/?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean&view=source&end=70#L56)

### L72 weylRep_cartanProduct

Apply the tensor action of $g,g^{-\mathsf T}$ to the identity in L56. By equivariance, the left side becomes the mixed weight action with its determinant twist, followed by $M$. By the rectangular Schur left multiplication formula the right side is the tensor of the actions of $g i_N$ and $g^{-\mathsf T}i_m$. Applying the left inverse of $M$ gives $\rho_{\mathrm{mix}}(g)\mathrm{cartanProduct}_I(y,\eta)=\mathrm{cartanProduct}_g(y,\eta)$. [Lean source · Proof](/?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean&view=source&end=76#L72)

### L78 weylNormSq_cartanProduct

Since $M$ is an isometry, the squared Gram norm of the product equals that of the tensor on the right of L56. The tensor inner product factors this into the squared norms of the two factors. Each column inclusion $i$ satisfies $i^*i=I$ and has zero extra determinant exponent. The rectangular Gram identity gives $S(i)^*G_{\mathrm{large}}S(i)=G_{\mathrm{small}}$. Hence each factor has the same squared norm as its input, and $\|\mathrm{cartanProduct}_I(y,\eta)\|^2=\|y\|^2\|\eta\|^2$. [Rectangular Gram identity](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean#l36-polyrepschur_conjtranspose_weylgram_schur) · [Lean source · Proof](/?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean&view=source&end=85#L78)

### L95 map_classSum

The class sum is a finite linear combination with rational coefficients. Between two $\mathbb Q$-modules an additive homomorphism $L$ preserves rational scalar multiplication. Moving $L$ into the sum gives $L(\mathrm{classSum}(f))=\mathrm{classSum}(L\circ f)$. [Lean source · Proof](/?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean&view=source&end=96#L95)

### L98 classSum_sum

At each double coset first sum the finite family $f_i$. Distribute the stabilizer weight over this sum and interchange the two finite sums to obtain the sum of the class sums of the $f_i$. [Lean source · Proof](/?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean&view=source&end=99#L98)

### L101 classSum_comm

Expand the two class sums into a finite double sum over the two sets of double cosets. Each coefficient is the product of the reciprocals of two stabilizer orders. These rational factors commute, so interchanging the two finite sums gives the other order of class summation. [Lean source · Proof](/?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean&view=source&end=102#L101)

### L104 mul_classSum

In a $\mathbb Q$-algebra, left multiplication by $a$ distributes over finite sums and commutes with rational scalar multiplication. This lets us move $a$ into the class sum on the left of each summand. [Lean source · Proof](/?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean&view=source#L104)

### L106 classSum_mul

Right multiplication by $a$ also distributes over finite sums and preserves rational scalar multiplication. Thus right multiplication of the class sum by $a$ can be performed on each summand. [Lean source · Proof](/?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean&view=source#L106)

### L108 smul_classSum_mem

Suppose the additive submonoid $P$ contains every $f(g)$ and every stabilizer order $a_g$ divides the natural number $M$. In the class sum multiplied by $M$, the summand for $g$ is $(M/a_g)f(g)$ with $M/a_g$ a natural number. Each term belongs to $P$ by closure under natural scalar multiplication, and the sum belongs to $P$ by additive closure. [Lean source · Proof](/?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean&view=source&end=110#L108)

### L112 classSum_le_card_mul_sq

Suppose $\sqrt{f(g)}\le M$ for every $g$. If $f(g)\le0$, then $f(g)\le M^2$ because a square is nonnegative. If $f(g)>0$, the square root bound gives $M\ge0$, so squaring the bound gives $f(g)\le M^2$. Each stabilizer has order at least $1$, so its reciprocal $a_g^{-1}$ lies between zero and $1$. Thus $a_g^{-1}f(g)\le a_g^{-1}M^2\le M^2$. Summing over the double coset representatives gives at most the number of double cosets times $M^2$. [Lean source · Proof](/?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean&view=source&end=113#L112)
