# Smooth Witt transformations and the top theta period

Construct a pair of real Fock data whose direct-sum period factors into the smaller-space slice contribution and the equal-rank theta value. A smooth local Witt transformation puts the slices near the standard frame into the required signature class.

### L19 exists_rapid_with_realSlice

Let $\tau$ be nonnegative, smooth, compactly supported and nonzero somewhere, and let $v$ be rapid. Choose a constant $\kappa$. Use the extension theorem for sections of the mixed model to give the new vector slices $\tau(x)\kappa\,\omega(1)v$. Smooth compact support together with the weighted norm bounds on $v$ makes the new vector rapid. The opposite splitting's slice at zero is the integral of these slices, with a fixed measure normalization from the vacuum measure and the coordinate change. Since $\int \tau>0$, choose $\kappa$ so that this integral is precisely $v$. [Lean source · normalization and the opposite slice at zero](/?file=src%2FNew%2FExchange%2FRealPair.lean&view=source&end=35#L15)

### L40 exists_contDiff_witt

Let $J$ be Hermitian and suppose the frame $x$ has invertible Gram matrix $x^*Jx$. Set $w=(x^*Jx)^{-1}x^*$, so $wJx=I$. Define the real-linear operator

$$
L(a)=(axw-xwa^*)J.
$$

The Hermitian inverse $(x^*Jx)^{-1}$ in the expression for $xw$ gives $L(a)^*J+JL(a)=0$ and $L(I)=0$. Hence $\exp L(a)$ preserves $J$. Consider $\mathcal F(a)=\exp L(a)\,(a-L(a))$. Its value at $I$ is $I$, and its derivative there is $L+(I-L)=I$. The local inverse function theorem supplies a smooth inverse near that point.

For $y$ sufficiently close to $x$, put $p(y)=I-(x-y)wJ$. Then $p(y)x=y$. Take the local inverse $a=\mathcal F^{-1}(p(y))$. We have

$$
y=\exp L(a)(a-L(a))x,\qquad
(a-L(a))x=xwa^*Jx .
$$

Taking $k(y)=\exp L(a)$ and $c=wa^*Jx$ now gives $k(y)xc=y$. A smooth extension of the local inverse gives the smooth unitary family on the entire frame space, with the claimed identity holding in a neighborhood of $x$. [Lean source · the operator and its smooth local inverse](/?file=src%2FNew%2FExchange%2FRealPair.lean&view=source&end=54#L37)

### L59 exists_stdExchange_top

Suppose $X$ has an adapted splitting over even-rank $W_1$ and $W_1$ has an adapted splitting along a line. Let $v$ be the rapid vector on the smaller side, and let $v_1$ be the rapid vector specifying the equal-rank value. The comparison spaces are $V'\oplus W_1$ and $V'$. Let $J$ be the signature matrix of the larger space and let $x_0=\binom I0$ be the inclusion frame.

**Align frames smoothly near the standard frame.** Near $x_0$ the matrix $x^*Jx$ is invertible. Use a smooth extension of matrix inversion on the relevant Gram matrices in the support of the cutoff. In the region where it agrees with inversion set

$$
z(x)=x(x^*Jx)^{-1}x^*Jx_0 .
$$

This projects $x_0$ onto the column space of $x$ using $J$. At a point where the cutoff at $z(x)$ is nonzero, the projection has the same column space as the frame of the slice. By L40 a unitary transformation $k(z(x))$ gives $x=k(z(x)) x_0 c$. Comparing Gram matrices gives $x^*Jx=c^*J_{V'}c$. This is the signature condition required wherever the larger slice is nonzero. [Lean source · smooth inversion, Witt transformation, and cutoff](/?file=src%2FNew%2FExchange%2FRealPair.lean&view=source&end=82#L63)

**Choose the real sections on both sides.** On the smaller side take the cutoff times the prescribed squared determinant norm as $\tau$ and apply L19 for a rapid extension whose opposite slice at zero is $v$. On the larger side at $x$, use two cutoff factors restricting $z(x)$ and the aligned frame $k(z(x))^{-1}x$. Apply the Weil action of $k(z(x))$ to the real direct-sum vector of $v\otimes v_1$ and multiply by the determinant powers prescribed by the infinite weight. The two cutoff conditions keep the parameters in a continuous image of a fixed compact set. The weighted norms are controlled by finite weighted norms of the two input vectors, so the section theorem produces a rapid vector on the larger side. [Lean source · the two slices and their weighted norm bounds](/?file=src%2FNew%2FExchange%2FRealPair.lean&view=source&end=104#L83)

**Compute the periods and apply the exchange proposition.** Apply the smooth alignment to the standard frame transformed by $h$. The adapted coordinates express the real slice on the larger side using the $V'$ slice and the equal-rank data for $W_1$. The direct-sum kernel product formula separates the factors. The even-rank integral for $W_1$ is constant and may be evaluated at the identity. The character weight formula cancels the determinant powers from the two sides, leaving the Levi factor prescribed by the lower-rank period proposition. The remaining cutoff weight is nonnegative and nonzero near the identity because the cutoff is positive near $x_0$. The period proposition now gives the exchange of the standard pair, normalized by the equal-rank ratio for $v_1$. The construction makes the smaller vector's opposite slice at zero equal to $v$. [Constancy of the even-rank integral](/proof/notes?file=src%2FNew%2FExchange%2FLowRankIdentity.lean#l75-thetalarge_eq_apply_one_of_even_rank) · [Deduction of exchange from the period identities](/proof/notes?file=src%2FNew%2FExchange%2FLowRankIdentity.lean#l111-stdexchange_of_periods) · [Lean source · separating kernels and normalizing the characters](/?file=src%2FNew%2FExchange%2FRealPair.lean&view=source&end=132#L105)

[Lean source](/?file=src%2FNew%2FExchange%2FRealPair.lean&view=source&end=132#L59)
