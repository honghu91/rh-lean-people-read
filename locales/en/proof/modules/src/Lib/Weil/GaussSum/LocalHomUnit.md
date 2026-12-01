# Fourier inversion on finite matrices, Gauss sums, and tensor composition

### L18 exists_primitive_residue_addChar

Let $\pi:\mathcal O\to R$ be a surjective ring map with $\pi(x)=0$ exactly when $gx\in\mathcal O$. Assume $\psi(t\,\mathcal O)$ is constantly $1$ exactly when $t\in\mathcal O$. If $\pi(x)=\pi(y)$ then $g(x-y)\in\mathcal O$, so $\psi(gx)/\psi(gy)=\psi(g(x-y))=1$. Thus $\psi(gx)$ depends only on $\pi(x)$ and its addition law defines an additive character $\varphi$ on the quotient. If $\varphi(\pi(x)\pi(s))=1$ for every $s$, then $\psi(gxs)=1$ for every $s\in\mathcal O$. Hence $gx\in\mathcal O$ and $\pi(x)=0$, proving primitivity of $\varphi$. [Lean source · Descend the character to the quotient and prove primitivity](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=24#L15)

### L31 matrixFourier

For a matrix function $f$ over a finite commutative ring $R$, fix an additive character $\psi$. At a frequency matrix $\rho$ of the transposed shape, define $\widehat f(\rho)=\sum_v f(v)\psi(\operatorname{tr}(\rho v))$. The trace gives a bilinear pairing between the two matrix spaces. [Lean source · Define the matrix Fourier transform](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=32#L29)

### L36 IsPrimitiveMulChar

Primitivity of a multiplicative character $\chi$ means every nonzero $a\in R$ admits an element $1+ca$ on which the value differs from both $0$ and $1$. The nonzero value makes $1+ca$ a unit, and the value different from $1$ detects the nonzero direction. [Lean source · Define primitivity of a multiplicative character](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=36#L34)

### L42 sum_addChar_dotProduct

Factor $\psi(z\cdot x)=\prod_i\psi(z_i x_i)$ and separate the finite sum into a product over coordinates. If $z_i=0$, the one-dimensional sum is $|R|$. If $z_i\ne0$, primitivity gives a translation multiplying the sum by a nontrivial character value, so the sum is zero. All factors are nonzero exactly when $z=0$, with product $|R^{a}|$. [Lean source · Factor the finite sum and apply one-dimensional orthogonality](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=46#L40)

### L48 sum_addChar_trace_mul

The trace $\operatorname{tr}(\rho v)$ is the dot product of the vectorized matrices $\rho^{\mathsf T}$ and $v$. Vectorization is a bijection of coordinate sets and preserves the finite sum and its cardinality. By L42 the matrix sum of the character equals the number of matrices when $\rho=0$ and is zero otherwise. [Lean source · Express the trace character as a dot-product character](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=51#L48)

### L56 matrixFourier_matrixFourier

Expand the two Fourier transforms and exchange the finite sums over $v$ and intermediate frequency $\rho$. Cyclicity of trace and the character law combine the phases into $\psi(\operatorname{tr}(\rho(v+y)))$. By L48 the inner sum contributes exactly when $v+y=0$, giving the size $D$ of the frequency space. Thus $\widehat{\widehat f}(y)=D f(-y)$. [Proof · Orthogonality of trace characters](#l48-sum_addchar_trace_mul) · [Lean source · Combine phases and keep the single term at the negated input](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=59#L53)

### L64 exists_sum_smul_addChar_trace_eq

Fourier transform $v\mapsto f(-v)/D$ to obtain the coefficients $c(\rho)$. Applying the transform again, the sign and factor $D$ from L56 cancel the initial reflection and normalization and give $f$. This represents $f$ as a linear combination of matrix trace characters. [Lean source · Obtain the coefficients by double transformation](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=66#L61)

### L73 matrix_gauss_sum

Let $\psi,\chi$ be primitive additive and multiplicative characters, respectively. Suppose the square-matrix function $S$ satisfies $S(gd)=\chi(\det g)S(d)$ for every invertible $g$. An invertible left change of variables in the Fourier sum gives

$$
\chi(\det g)\widehat S(yg)=\widehat S(y).
$$

For invertible $y$, take $g=y^{-1}$ to obtain $\widehat S(y)=\chi(\det y)^{-1}\widehat S(1)$. Now suppose $\widehat S(y)\ne0$. If a nonzero matrix $V$ satisfies $yV=0$, choose a nonzero entry $V_{ij}$. Primitivity supplies $c$ with $\chi(1+cV_{ij})$ nonzero and different from $1$. Set $g=1+c(Ve_j)e_i^{\mathsf T}$. The rank-one determinant formula gives the unit $\det g=1+cV_{ij}$, so $g$ is invertible, and $yg=y$. Equivariance forces $\chi(\det g)=1$, a contradiction. Thus left multiplication by $y$ is injective and hence surjective on the finite matrix ring, giving $z$ with $yz=1$. Since $yzy=y$, injectivity gives $zy=1$. Therefore $y$ is invertible, proving that $\widehat S$ vanishes at every noninvertible matrix.

Substitute the complete formula for $\widehat S(y)$ into double Fourier inversion at $-I$. The inverse multiplicative character on units and the negative additive character are the respective complex conjugates. This gives

$$
\overline{\sum_y\chi(\det y)\psi(\operatorname{tr}y)}\,
 \widehat S(1)
=S(1)\,|\mathrm M_a(R)|.
$$

Taking $S(y)=\chi(\det y)$ also gives that the squared modulus of the Gauss sum equals the size of the square-matrix space. [Proof · Double Fourier transformation](#l56-matrixfourier_matrixfourier) · [Lean source · Exclude singular frequencies by a rank-one perturbation and invert at the negative identity](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=85#L68)

### L89 compUpTo

Given linear maps $L_i:M_i\to M_{i+1}$, start with the identity of $M_0$. At each step compose on the left with the next $L_i$. Thus at step $j$ we have $L_{j-1}\circ\cdots\circ L_0$. [Lean source · Define iterated composition by recursion](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=90#L87)

### L96 exists_GL_smul_single

Suppose $v_j$ is a unit. Replace column $j$ of the identity by $v$. The resulting determinant is $v_j$, so the matrix is invertible. First send the $i$th standard basis vector to the $j$th by a transposition, then apply the column-replacement matrix. This sends the $i$th standard basis vector to $v$. [Lean source · Use a unit coordinate to replace a column, then permute the input column](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=99#L94)

### L103 index_stabilizer_GL_vector

Over a finite field every nonzero vector has a unit coordinate, so L96 puts all nonzero vectors in the orbit of one standard basis vector. Invertible transformations preserve being nonzero, so the orbit has $|F|^n-1$ elements. Its bijection with the stabilizer cosets gives this index. [Lean source · Identify the orbit and apply the orbit-stabilizer formula](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=107#L101)

### L115 TensorChain

Start with $\mathbb C$ at step zero and tensor $S_j$ on the left at each step. Step $j$ is therefore the parenthesized product $S_{j-1}\otimes\cdots\otimes S_0$ in this convention. [Lean source · Construct the complex tensor chain recursively](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=115#L113)

### L119 TensorChain.pure

Start from scalar $1$ and at step $i$ tensor the given $f_i$ on the left. Compose these maps by L89 to obtain $f_{j-1}\otimes\cdots\otimes f_0$. [Lean source · Compose the maps forming pure tensors one factor at a time](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=120#L117)

### L124 TensorChain.liftInPairs

Given bilinear maps $b_i:S_i\times M_i\to M_{i+1}$, take $s\in S_{2i},s'\in S_{2i+1}$ to the linear operator $b_{2i+1}(s')\circ b_{2i}(s)$. This is bilinear in $s,s'$, so the tensor product universal property extends it to a linear map from $S_{2i}\otimes S_{2i+1}$. [Lean source · Compose the operators and extend by the tensor product universal property](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=125#L122)

### L129 TensorChain.lift

Fix $x\in M_0$. At step zero send $c$ to $cx$. Given the step $j$ map, send $s\in S_j$ and an earlier tensor $t$ to $b_j(s,\operatorname{lift}_j(x)(t))$. This is bilinear and extends to a linear map on the next tensor space. [Lean source · Extend each step by bilinearity](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=130#L127)

### L134 TensorChain.lift_pure

Induct on the step count. At step zero, $1x=x$. On adding a pure factor, L129 first takes the image of the old tensor and then applies $b_j(f_j)$, exactly the next operation in the composition. [Lean source · Check the pure tensor formula by induction](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=136#L132)

### L139 TensorChain.map

Given endomorphisms $t_i$ of each $S_i$, at step $i$ replace the new vector by $t_i(s)$ and tensor it on the left of the existing result. The maps constructed by L129 yield the tensor product of the endomorphisms. [Lean source · Construct the endomorphism using the recursive tensor map](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=139#L137)

### L141 TensorChain.map_pure

Apply L134 to the maps in L139. Each pure factor becomes $t_i(f_i)$, so the whole pure tensor maps to the pure tensor of the new factors. [Lean source · Substitute the pure tensor formula](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=141#L141)

### L143 TensorChain.pure_smul

Assume $g_i=c_i f_i$ for $i<m$. Step zero has the empty product. In the induction step, use bilinearity to extract $c_m$ from the new factor and the previously accumulated scalar from the old tensor. This yields scalar product $\prod_{i<m}c_i$. [Lean source · Pull out both scalar factors at each step](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=145#L143)

### L147 TensorChain.pure_congr

When the first $m$ factors agree, take all coefficients to be $1$ in L143. The pure tensors at step $m$ are equal. [Lean source · Specialize the scalar family to one](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=148#L147)

### L152 TensorChain.liftInPairs_pure

Induct on the number $p$ of double steps. Both maps start at the identity. On adding a pair of pure factors, L124 gives exactly the composite of the two corresponding single-step maps. The induction hypothesis and associativity of composition give equality through $2p$ steps. [Lean source · Expand every double step into adjacent single steps](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=153#L150)

### L155 isUnit_of_mapMatrix

If the entrywise image of a square matrix under $f$ is invertible, its determinant is a unit. Determinants commute with the entrywise map, so $f(\det M)$ is a unit. A local ring homomorphism reflects units, giving that $\det M$ is a unit and $M$ is invertible. [Lean source · Reflect matrix invertibility through the determinant](/?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean&view=source&end=157#L155)
