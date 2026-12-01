# Second-order expansion of principal minors near the identity

Use the Frobenius norm throughout. For $\|X\|\le1/2$, define the matrix logarithm by $\log(1+X)=\int_0^1(1+sX)^{-1}X\,ds$. Jacobi's formula gives $\det(1+X)=\exp(\operatorname{tr}\log(1+X))$. [The matrix logarithm and Jacobi's formula](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean#l42-logoneadd "Starts at the first subsection for these definitions or lemmas")

### L18 exists_det_compress_eq_exp_logOneAdd

Let $P,Q$ be orthogonal projections, $\|X\|\le\delta\le1/2$, $A=[P,X]$, and $D=Q-P$. Assume $Y$ satisfies $\operatorname{tr}([P,Q]Y)=0$, $\|A-Y\|\le\delta c$, and $\|Y\|,\|D\|\le c$. Multiplication by a projection does not increase the Frobenius norm, so Jacobi's formula applies to $PX$. Set

$$
r=\int_0^1\left[
\operatorname{tr}(V PX)-\operatorname{tr}(Q W X)+\frac{s}{2}\operatorname{tr}(Y^2)
\right]ds,\quad
W=(I+sX)^{-1},\quad V=(I+sPX)^{-1}.
$$

This integral records the difference between the two logarithm traces and the quadratic correction. It gives $\det(I+PX)=\exp(\operatorname{tr}(Q\log(I+X))-\operatorname{tr}(Y^2)/4+r)$. [Lean source · Choose the error integral and recover the determinant](/?file=src%2FNew%2FDiscreteSeries%2FMinorExpansion.lean&view=source&end=28#L15)

Write $Z=W-I$ and $N=Z(AZ+A)+AZ$, so $N+A=WAW$. By $(I+sX)W=(I+sPX)V=I$, the identities $P^2=P$ and $Q^2=Q$, and cyclicity of trace, the integrand is

$$
\begin{aligned}
&\operatorname{tr}\bigl([P,Q](A-Y+ZA-s(N+A)X)\bigr)\\
&\quad-\operatorname{tr}\bigl(sPA((N+A)(V-I)+N)\bigr)\\
&\quad-\operatorname{tr}\bigl((D-2PD)D(X+ZX)\bigr)
-\frac{s}{2}\operatorname{tr}\bigl((A-Y)(A+Y)\bigr).
\end{aligned}
$$

Here $(P+Q-I)D=[P,Q]$, and the inserted $[P,Q]Y$ term has zero trace. [Lean source · Rearrange the integrand using inverse identities](/?file=src%2FNew%2FDiscreteSeries%2FMinorExpansion.lean&view=source&end=40#L29)

The inverse estimates give $\|Z\|,\|V-I\|\le2\delta$, and we have $\|A\|\le3c/2$. Hence $\|N\|\le9\delta c$ and $\|N+A\|\le6c$. Also $\|[P,Q]\|\le2c$ and $\|D-2PD\|\le3c$. Apply $|\operatorname{tr}(MN)|\le\|M\|\|N\|$ to each summand. The four terms are bounded by $20\delta c^2$, $32\delta c^2$, $6\delta c^2$, and $2\delta c^2$, respectively. Integration over the unit interval gives $|r|\le100\delta c^2$. [Lean source · Bound the four errors in the Frobenius norm](/?file=src%2FNew%2FDiscreteSeries%2FMinorExpansion.lean&view=source&end=44#L41) · [Bounds for inverses near the identity](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean#l33-inv_one_add_bounds)

[Lean source](/?file=src%2FNew%2FDiscreteSeries%2FMinorExpansion.lean&view=source&end=44#L18)

### L49 exists_principalMinor_eq_exp

Assume the parameter $l$ satisfies the gap condition, let $g$ be a signature-unitary matrix, and put $X=g-I$ and $\epsilon=\|X\|<10^{-3}$. In the orders given by $l$ and $-l$, take the strictly triangular masks $b,u$ of $X$ in the same-sign blocks. Define $y=(I-u)g(I-b)$. A mask does not increase the Frobenius norm, and expansion gives $\|y-I\|\le4\epsilon$. The matrices needed for the two shifts have positive definite Hermitian parts, so the Flensted–Jensen formula gives $\psi_l(g)=\mathrm{FJ}_l(I,y)$. On coordinate subspaces indexed by the larger parameters, the two factors restrict to triangular blocks with diagonal one, and taking the corresponding principal blocks preserves the product. Thus $y$ and $g$ have the same principal minors on those subspaces, including the full determinant. [Triangular shifts of the Flensted–Jensen integral](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean#l91-flenstedjensen_shift_eq_conj) · [Lean source · Triangular corrections and preserved principal minors](/?file=src%2FNew%2FDiscreteSeries%2FMinorExpansion.lean&view=source&end=70#L46)

Now let $P$ project onto coordinates with the smaller parameters. For a maximal compact element $k$, put $Q=kPk^*$. Write $A=[P,X]$, $B=[P,u]$, $C=[P,b]$, and $T=A-B-C$. The sum $B+C$ is the same-sign block part of $A$ and $T$ is the opposite-sign part. The projection and the compact group preserve the sign blocks, so $\operatorname{tr}([Q,P]T)=0$ and $\|Q-P\|=\|[P,k]\|$. Apply the preceding lemma to the compression of $g$ by $I-P$, of $y$ by $I-P$, and of $y$ by $Q$, using the second-order approximation matrices $-A,-T,T$, respectively. [Lean source · The projections and the three approximation matrices](/?file=src%2FNew%2FDiscreteSeries%2FMinorExpansion.lean&view=source&end=90#L71)

For the approximation bounds, set $m=X-u-uX$, so $y-I=m-b-mb$. Expand the commutator with $P$. Since $\|[P,u]\|,\|[P,b]\|\le\|A\|$ and $\|m\|\le(2+\epsilon)\epsilon$, this gives $\|[P,y-I]-T\|\le7\epsilon\|A\|$. Switching to $Q$ adds at most $8\epsilon\|Q-P\|$. Thus the three applications can use $c=\|A\|,\,4\|A\|,\,4(\|A\|+\|[P,k]\|)$, respectively. Multiply the second and third exponentials and divide by the first. Use equality of the complementary principal minors and $\det y=\det g$ to obtain the following exponent for $\Delta_P(k^*yk)$

$$
\operatorname{tr}(P\log g)+\tfrac14\operatorname{tr}(A^2-2T^2)
+r_Q+r_{y,\perp}-r_{g,\perp}.
$$

[Lean source · Commutator expansion and comparison of three determinants](/?file=src%2FNew%2FDiscreteSeries%2FMinorExpansion.lean&view=source&end=104#L74)

Let $S$ be the signature matrix and $V=g^{-1}-I$. The unitary relation and $PS=SP$ give $A^*=Sg^{-1}Ag^{-1}S$. The traces of products of the same-sign and opposite-sign block parts vanish, so $\operatorname{tr}(A^2-2T^2)=\operatorname{tr}(A S A S)$. By these identities and $\|V\|\le2\epsilon$, replacing the quadratic term by $\|A\|^2/4$ changes it by at most $2\epsilon\|A\|^2$. Add this to the three errors and use $(a+b)^2\le2(a^2+b^2)$ to get

$$
\Delta_P(k^*yk)=\exp\bigl(\operatorname{tr}(P\log g)+\|A\|^2/4+r\bigr),
\quad |r|\le200000\,\epsilon(\|A\|^2+\|[P,k]\|^2).
$$

[Lean source · The signature-unitary identity gives the positive quadratic term](/?file=src%2FNew%2FDiscreteSeries%2FMinorExpansion.lean&view=source&end=109#L91)

[Lean source](/?file=src%2FNew%2FDiscreteSeries%2FMinorExpansion.lean&view=source&end=109#L49)
