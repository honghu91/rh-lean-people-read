# Projection onto the lowest K-type and vanishing outside the root cone

### L21 integral_conj_weightMinors_mul_dsCoeff

Let $x,b$ lie in the signed unitary group, let $l=2\lambda$ satisfy the gap condition, and let $\nu$ be $K$-dominant for the order $-l$. Write $\Lambda=\lambda+\rho-2\rho_c$ for the lowest weight and put $\mu=\lambda+\rho$. Assume $\nu=\Lambda$ or that $\nu-\Lambda$ lies outside the root cone. Choose an integral ordering $o$ so that $l_i>l_j$ implies $o_i<o_j$, and put $N=\langle o,\nu-\Lambda\rangle\ge0$. If $\nu=\Lambda$, take $o=-l$ to get $N=0$. Otherwise the definition of the root cone gives a choice of $o$ with $N>0$. The entries of $l$ are distinct, so the coordinate order is determined. Thus $\nu$ remains dominant for $o$ and $-\mu$ is dominant for $-o$. Let $m_w$ be the product of weight minors and $c_\Lambda=\int_K|m_\Lambda(k)|^2\,dk$ the normalizing constant. [Definition of the coefficient integral](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean#l106-hcparamflenstedjensen) · [Definition of the root cone](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean#l233-hcparamrootcone) · [Lean source · choosing an integer ordering that detects the root cone](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FKTypeProjection.lean&view=source&end=31#L16)

Join the identity to $b$ by a real-analytic path $b(t)$. The projection integral and the proposed right side are both real analytic in $t$. For the integral, use analyticity of the coefficient and integration of analytic families over the compact group. The identity theorem reduces the equality to $b(t)$ sufficiently close to the identity. Let $a$ be the sign-block diagonal part of $x$ and put $z=a^{-1}x$. For $\psi_\lambda(xkb(t))$ take the block-diagonal factor $ak$, since $k^{-1}zk b(t)$ remains strictly accretive uniformly for $k\in K$. Expanding the coefficient integral and rearranging the two compact group variables gives the original projection as [Real-analytic paths from the identity](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean#l68-exists_analytic_path)

$$
\frac1{c_\Lambda}\iint_{K^2}
m_\nu(kj^{-1})
\frac{m_\Lambda(aj)\overline{m_\Lambda(k)}}
{m_{-\mu}(j^{-1}zj\,k^{-1}b(t)k)}\,dj\,dk .
$$

This uses $\overline{m_\nu(k)}=m_\nu(k^{-1})$ and translation invariance of Haar measure on the compact group. [Analyticity of the coefficient integral](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean#l42-hcparamanalyticat_dscoeff) · [Lean source · reduction near the identity and change of the two compact group variables](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FKTypeProjection.lean&view=source&end=60#L32)

Right-translate the second variable by $k\mapsto k d(s)$, where $d(s)=\operatorname{diag}(s^{o_i})$ and $|s|=1$. Haar measure is invariant, so we may first average in $s$ on the circle. For $S_k=k^{-1}b(t)k$ close to $I$, use the entire factorization for order $-o$

$$
d(s)^{-1} S_k d(s)=A_k(s)d(s)^{-1}B_kd(s),
\qquad A_k(0)=I .
$$

The value of the weight $-\mu$ character on the last triangular factor depends only on $B_k$, because diagonal conjugation leaves its diagonal unchanged. The factor $A_k(s)$ can be taken sufficiently close to $I$ throughout the closed disc. The remaining matrix in the denominator stays strictly accretive, so the resulting factor is analytic on the disc. The numerator $\overline{m_\Lambda(kd(s))}$ contributes $s^{-\langle o,\Lambda\rangle}$. Pair it with $m_\nu(kd(s)j^{-1})$ to obtain the standard circle average of weight $\nu$ times the remaining factor $s^{N}$. [Factorization with an entire factor](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean#l146-eventually_exists_torus_entire_factor) · [Lean source · extracting the torus powers and the triangular character](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FKTypeProjection.lean&view=source&end=68#L53)

The circle mean evaluates the analytic factor at zero. If $N>0$, the factor $s^N$ gives zero, so the projection vanishes. If $\nu=\Lambda$, then $N=0$. The mean formula contributes $m_\Lambda(j^{-1})m_\Lambda(k)$ and the remaining factors use $A_k(0)=I$. The double integral separates as

$$
\frac1{c_\Lambda}
\left(\int_K\frac{m_\Lambda(aj)\overline{m_\Lambda(j)}}{m_{-\mu}(j^{-1}zj)}\,dj\right)
\left(\int_K\frac{|m_\Lambda(k)|^2}{m_{-\mu}(k^{-1}b(t)k)}\,dk\right).
$$

The first integral is $c_\Lambda\psi_\lambda(x)$. The second is $c_\Lambda\psi_\lambda(b(t))$, using $I$ as the block-diagonal factor in the decomposition of the path element. The result is $c_\Lambda\psi_\lambda(x)\psi_\lambda(b(t))$. Analytic continuation along the path from the identity neighbourhood to $t=1$ establishes the formula. [Circle mean of the weight minors](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean#l167-isholofweightcircle_mean_weightminors) · [Lean source · taking the circle mean at zero](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FKTypeProjection.lean&view=source&end=69#L45)

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FKTypeProjection.lean&view=source&end=69#L21)
