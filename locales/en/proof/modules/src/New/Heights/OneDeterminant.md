# Spanning by translates and heights of Gram determinants

Inner products are conjugate-linear in the first variable. Vectors over finite fields are columns, and tensor products of complex inner product spaces use the product inner product.

## A finite-group estimate with weights of positive type

### L22 inner_sum_sum_eq_card_mul

Let $G$ be finite and assume $\langle u_a,v_b\rangle=f(a^{-1}b)$. Expand the inner product of the two sums. For fixed $a$, the map $b\mapsto a^{-1}b$ permutes $G$, so the inner sum equals $\sum_{s\in G}f(s)$. Summing over $a$ gives the following identity.

$$
\left\langle\sum_a u_a,\sum_b v_b\right\rangle=|G|\sum_{s\in G}f(s).
$$

[Lean source · Expand the double sum and permute by left multiplication](/?file=src%2FNew%2FHeights%2FOneDeterminant.lean&view=source&end=23#L22)

### L28 card_mul_sum_det_le

Let $\pi$ be a representation of the finite group $G$ on $\mathbb F_q^n$. Take $A,A'$ to be $n\times m$ matrices. Suppose the real weights satisfy $\Theta(s)\ge0$ and that vectors $u_a$ in a complex inner product space satisfy $\langle u_a,u_b\rangle=\Theta(a^{-1}b)$. For every nonzero coefficient vector $v$, assume the stabilizers of $Av$ under $\pi$ and of $A'v$ under the inverse transpose representation each have total $\Theta$ weight at most $Y\ge0$. Set $B_s=A'^{\mathsf T}\pi(s)A$. We prove the following bound.

$$
q\sum_{\det B_s=0}\Theta(s)\le2\sum_{s\in G}\Theta(s)+q^m q^{n/2}Y.
$$

**Detect singular matrices with an additive character.** Choose a nontrivial additive character $\psi$ of $\mathbb F_q$. For each $s$, we have the following identity.

$$
\sum_{y\in\mathbb F_q^m}\frac{1}{q^m}\sum_{v\in\mathbb F_q^m}\psi(y^{\mathsf T}B_s v)
=|\ker B_s^{\mathsf T}|.
$$

The average over $v$ is the indicator of $B_s^{\mathsf T}y=0$ by character orthogonality. If $B_s$ is singular, the kernel has at least $q$ elements. Therefore the claimed left side is bounded by summing over $s$ with weights $\Theta(s)$, summing over $y$, and averaging over $v$. [Lean source · Additive character orthogonality and the size of a nonzero kernel](/?file=src%2FNew%2FHeights%2FOneDeterminant.lean&view=source&end=46#L39)

**Control the nonzero frequencies with two tensor sums.** For $y,v\ne0$ put $z=A'y$, $x=Av$, and $r=q^{n/2}$. Write $\delta_w$ for the coordinate basis vectors on $\mathbb F_q^n$ and $f_z(w)=\psi(-z^{\mathsf T}w)/r$ for the Fourier basis vectors. Each family is orthonormal. Define the two tensor sums below.

$$
U=\sum_{a\in G} f_{\pi(a)^{-\mathsf T}z}\otimes u_a,\qquad
V=\sum_{b\in G}\delta_{\pi(b)x}\otimes u_b .
$$

Expand $\|U\|^2$ and $\|V\|^2$. Orthonormality and the group-sum identity make these squared norms equal to $|G|$ times the weights of the stabilizers of $z$ and $x$, respectively. Each squared norm is thus at most $|G|Y$. In the cross inner product, the inner product of the basis factors is $r^{-1}\psi(z^{\mathsf T}\pi(a^{-1}b)x)$, giving the following identity.

$$
\langle U,V\rangle=\frac{|G|}{r}\sum_s \Theta(s)\psi(y^{\mathsf T}B_s v).
$$

By Cauchy–Schwarz the absolute value of the weighted sum on the right is at most $rY$. [Lean source · The squared norms of the two tensor sums](/?file=src%2FNew%2FHeights%2FOneDeterminant.lean&view=source&end=38#L32) · [Lean source · The cross inner product and the two stabilizers](/?file=src%2FNew%2FHeights%2FOneDeterminant.lean&view=source&end=54#L47)

**Include the zero frequencies.** The contribution from $y=0$ is $\sum_s\Theta(s)$. The case $v=0$ has weight $q^{-m}$ in the average and contributes at most the same amount after summing over $y$. Each remaining pair contributes at most $rY$, so the average followed by the sum over $q^m$ values of $y$ contributes at most $q^m rY$. Add the three bounds. [Lean source · Separate the zero frequencies and sum the bounds](/?file=src%2FNew%2FHeights%2FOneDeterminant.lean&view=source&end=43#L39)

[Lean source](/?file=src%2FNew%2FHeights%2FOneDeterminant.lean&view=source&end=54#L28)

## A Hilbert–Schmidt bound

### L58 dyadSum

Fix an orthonormal basis $b$. For each vector $v_x$, take the conjugates of its coordinates relative to $b$ to form $\overline{[v_x]_b}$. Tensor this vector with $v_x$ and sum to obtain $\sum_x\overline{[v_x]_b}\otimes v_x$. [Lean source · Tensor sum of conjugate coordinates and vectors](/?file=src%2FNew%2FHeights%2FOneDeterminant.lean&view=source&end=58#L56)

### L60 inner_dyadSum

Fix an orthonormal basis $b$ and put $D(v)=\sum_x\overline{[v_x]_b}\otimes v_x$, the tensor sum `dyadSum`. For each pair $x,y$, the first tensor factors have inner product $\langle w_y,v_x\rangle$ and the second factors have inner product $\langle v_x,w_y\rangle$. Their product is $|\langle w_y,v_x\rangle|^2$. Expanding the inner product of the two tensor sums gives $\langle D(v),D(w)\rangle=\sum_{x,y}|\langle w_y,v_x\rangle|^2$. [Lean source · Expand the inner product in basis coordinates](/?file=src%2FNew%2FHeights%2FOneDeterminant.lean&view=source&end=62#L56)

### L67 finrank_sub_le_re_inner_dyadSum

Let $P:\mathbb C^n\to H$ and $R:H\to H$ be linear maps and take subspaces $U\subseteq\mathbb C^n$ and $A\subseteq H$. Assume $Pv-RPv\in A$ for all $v\in U$ and $\sum_x\|(P^*P-I)e_x\|\le\varepsilon$, where $e_x$ is the coordinate basis. Then the following bound holds.

$$
\dim U-\varepsilon-\sum_x\|RP e_x\|^2
\le \sum_x\|\pi_A P e_x\|^2
$$

Here $\pi_A$ is the orthogonal projection onto $A$. The right side is the real part of the inner product of the dyad sums in Lean.

Take an orthonormal basis $u_j$ of $U$. By cyclicity of trace we obtain the following identity.

$$
\sum_j\|Pu_j\|^2-\dim U=\operatorname{tr}(\pi_U(P^*P-I)).
$$

Compute the trace in the coordinate basis. Since orthogonal projection is a contraction, the absolute value of each term is at most $\|(P^*P-I)e_x\|$. Thus $\sum_j\|Pu_j\|^2\ge\dim U-\varepsilon$. The hypothesis gives $\pi_{A^\perp}Pu_j=\pi_{A^\perp}RPu_j$, so Pythagoras gives $\|Pu_j\|^2\le\|\pi_APu_j\|^2+\|RPu_j\|^2$. Extend $u_j$ to an orthonormal basis of the whole space. Each sum of squared norms is bounded by its full squared Hilbert–Schmidt norm, which can be computed by summing over $e_x$. Use the preceding tensor inner product formula and Parseval's identity on $A$ to express the right side. [Lean source · Trace, squared norms, and orthogonal projection](/?file=src%2FNew%2FHeights%2FOneDeterminant.lean&view=source&end=82#L64)

## Few translates and completion to a basis

### L90 IsSpread

Consider a family of linear maps $B_s:V\to W$ and a parameter $\eta$. For every subspace $F\subseteq W$, put $\varphi=\dim F/\dim W$. Lean assigns the ratio zero when the target space is zero. The condition asks for some $s$ such that $\dim B_s^{-1}(F)\le((1+\varphi)/2+\eta)\dim V$. When $F$ has large codimension, an appropriate $B_s$ thus has a large image in $W/F$. [Lean source · The inverse-image condition for the translates](/?file=src%2FNew%2FHeights%2FOneDeterminant.lean&view=source&end=92#L88)

### L97 exists_few_translates

Assume $\eta>0$ and $\dim V>0$, with a family of linear maps $B_s:V\to W$. For every subspace $F\subseteq W$, suppose some $s$ satisfies the following inequality.

$$
\dim B_s^{-1}(F)\le\left(\frac{1+\dim F/\dim W}{2}+\eta\right)\dim V .
$$

We seek a finite index set $J$ of cost $|J|\dim V\le5\dim W\log(1+\eta^{-1})$ such that the dimension of $F_J=\sum_{s\in J}\operatorname{im}B_s$ is at least $(1-4\eta)\dim W$. If $W=0$, use the empty set.

Set $D=\dim W>0$, $\theta=\operatorname{codim}F_J/D$, and $P(F_J)=5D\log(1+\theta/\eta)$. Among finite sets satisfying $|J|\dim V+P(F_J)\le5D\log(1+\eta^{-1})$, choose one that maximizes $\dim F_J$. The empty set qualifies, and only finitely many dimensions are possible. If $\theta>4\eta$, the hypothesis and rank-nullity yield a new image to add, with the resulting relative codimension $\theta'$ satisfying $D(\theta-\theta')\ge(\theta/2-\eta)\dim V>0$. Use $\log u\le u-1$ to estimate the change in the potential.

$$
P(F_{J\cup\{s\}})-P(F_J)
\le -\frac{5D(\theta-\theta')}{\eta+\theta}
\le -\dim V .
$$

The last step is equivalent to $5(\theta/2-\eta)\ge\eta+\theta$, which follows from $\theta>4\eta$. Thus the new set stays within budget and has strictly larger span, a contradiction. So $\theta\le4\eta$. Nonnegativity of the potential gives the cost bound, and the codimension bound gives the dimension estimate. [The inverse-image hypothesis](#l90-isspread) · [Lean source · Maximality and the logarithmic bound](/?file=src%2FNew%2FHeights%2FOneDeterminant.lean&view=source&end=111#L94)

### L115 exists_extend_basis_of_span_eq_top

Let the independent family $y$ span $U$ and take $\pi:V\to V/U$. If $S$ spans $V$, then $\pi(S)$ spans $V/U$. Choose a basis from this image and lift each basis vector to an element $z_j$ of $S$. Applying $\pi$ to a linear relation on $y,z$ makes the coefficients of $z$ vanish. The independence of $y$ makes the remaining coefficients vanish. There are $\dim U+\dim(V/U)=\dim V$ vectors, so they form the required basis. [Lean source · Choose a quotient basis and lift it](/?file=src%2FNew%2FHeights%2FOneDeterminant.lean&view=source&end=122#L113)

## Bound the height using one Gram determinant

### L129 one_determinant

Let $x$ be a basis of $W$. Suppose $u_\vartheta:W\to H_\vartheta$ is linear and $u_o$ is injective. Write $G_\vartheta=\operatorname{Gram}(u_\vartheta x)$ and $D_\vartheta=\det G_\vartheta$. Both Gram determinants contain the same change-of-basis factor, so the squared volume ratio is $Q_\iota=D_{\vartheta_\iota}/D_o$. We have $D_o\ne0$. Assume $|\sigma(D_o)|\le e^\alpha$, and suppose $\gamma_\iota\ne0$ gives a height bound $g$ for $|\gamma_\iota|^{-2}$.

For $\iota=(p,\jmath)$, the local condition at each embedding $j$ supplies a matrix $M_j$ whose linear combinations of $u_{\vartheta_\iota}x$ lie in $\Lambda_{\iota,j}$ and whose determinant satisfies the following bound.

$$
|j(\det M_j)|_p\ge e^{-e_p}|j(\gamma_\iota)|_p^k .
$$

Suppose inner products between $\Lambda_{\iota,j\circ{\rm conj}}$ and $\Lambda_{\iota,j}$ are integral under $j$, and suppose $\sum_p e_p\le\delta$ over every finite set of primes. We prove that $Q$ has height at most $\alpha+2\delta+kg$. [Lean source · Complex and local hypotheses and the determinant ratio](/?file=src%2FNew%2FHeights%2FOneDeterminant.lean&view=source&end=137#L124)

Take $M_-=M_{\jmath\circ{\rm conj}}$ and $M_+=M_{\jmath}$. The mixed Gram matrix of the two recombined families is $\overline{M_-}\, G_{\vartheta_\iota} M_+^{\mathsf T}$. Every entry is integral under $\jmath$, so the local absolute value of its determinant is at most $1$. Combine the determinant lower bounds for the two changes of vectors with $\overline\gamma_\iota\gamma_\iota=|\gamma_\iota|^2$ to get the following estimate.

$$
\bigl|\jmath(D_o Q_\iota(|\gamma_\iota|^2)^k)\bigr|_p\le e^{2e_p}.
$$

Using $D_o$ as auxiliary number, $\alpha$ as the complex bound, and $2e_p$ as the local bounds gives height at most $\alpha+2\delta$ for $Q_\iota(|\gamma_\iota|^2)^k$. Multiply by $|\gamma_\iota|^{-2k}$, with height cost at most $kg$, to cancel the correction factor and obtain the required bound. [Lean source · Local integrality of the mixed Gram matrix](/?file=src%2FNew%2FHeights%2FOneDeterminant.lean&view=source&end=149#L137) · [Multiplication and powers of heights](/proof/notes?file=src%2FNew%2FHeights%2FHeights.lean#l47-heightlemul)

[Lean source](/?file=src%2FNew%2FHeights%2FOneDeterminant.lean&view=source&end=149#L129)
