# Rapid sections of the mixed model by Fourier inversion

### L15 MixedModel.exists_section

Let $h$ be a mixed model with direction matrices $L,I,K$. Given a smooth compactly supported scalar function $\tau(x)$, a smooth unitary matrix $U(x)$ and a rapid vector $\xi$, we construct a rapid vector $\Phi$ in the larger Fock space with slices $\Phi[x]=\tau(x)\omega_0(U(x))\xi$. Rapidity means that the absolute moments with every polynomial weight are finite. [Slice identity of the mixed model](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean#l133-mixedmodel) · [Weighted-moment definition of a rapid vector](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean#l40-israpiddatum)

**Construction of the candidate vector.** Write $R(v)$ for the real Heisenberg translation in the larger model and $v_0$ for the vacuum. Set $A(x)=I U(x)$ and write $m_-(U(x))$ for the principal minor of $U(x)$ on the negative indices. Put

$$
d(x)=\tau(x)\overline{m_-(U(x))}e^{\|x\|^2},
\qquad G_y(x)=d(x)\,\xi(y)\,R(A(x)y)v_0 .
$$

The squared norm in the exponent is the sum of the Hermitian squares of the coordinates. All the $G_y$ vanish outside a common compact set. Take the Fourier transform $\widehat G_y(b)$ in $x$, let $k(b)=-\pi i Kb$, and define the candidate

$$
\Phi=\int_y\int_b R(k(b))\widehat G_y(b)\,db\,d\mu(y).
$$

The integrand is strongly measurable. Evaluation, translation and the coefficients are continuous in their parameters, and the vector-valued Fourier transform is an integral over the common compact support. [Lean source · Construction of the vacuum translations, Fourier transform and integral](/?file=src%2FLib%2FWeil%2FMixedModel%2FRapidSections.lean&view=source&end=36#L19)

**Rapid decay and absolute integrability.** At an evaluation point $w$ in the larger model, the translated vacuum $R(A(x)y)v_0(w)$ is $e^{q(y,w,x)}$, where $q$ is smooth and homogeneous of degree $2$ under simultaneous real scaling of $(y,w)$. Its absolute value is a Gaussian centered at $A(x)y$. Put $r=1+\|y\|+\|w\|$. Apply the Fourier estimate on the common compact support with parameter $(y,w)/r$ and scale $r^{-2}$. For each nonnegative integer $M$ this gives

$$
(1+\|b\|)^M|\widehat G_y(b)(w)|
\le C_M r^{2M}|\xi(y)|\sup_{x\in\operatorname{supp}d}
 |v_0(w-A(x)y)|.
$$

Evaluation is continuous and commutes with the vector-valued Fourier integral. The operator norm of $A$ is bounded on the compact support, so $r\le C(1+\|y\|)(1+\|w-A(x)y\|)$. The Gaussian absorbs any polynomial in the displacement and leaves a polynomial weight in $y$. For each $N$, the translation $R(k(b))$ increases the moment of order $N$ by a factor at most $(1+\|k(b)\|)^N$. Choose $M$ so that the Fourier decay absorbs this factor and leaves an integrable power in $b$. Use the Gaussian to absorb the weight in $w$ and leave an integrable power there as well. For each order the triple integral is thus bounded by the integral of a product of integrable reciprocal powers in $b,w$ and a factor $|\xi(y)|(1+\|y\|)^P$. The latter is integrable by the rapidity of $\xi$. The weighted integrals are finite in every order, so the Bochner integral exists and gives a rapid vector. [Fourier decay for compactly supported parameter families](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSmoothMatrices.lean#l99-exists_pow_mul_norm_fourier_le) · [Lean source · Quadratic scaling and the integrable majorant](/?file=src%2FLib%2FWeil%2FMixedModel%2FRapidSections.lean&view=source&end=75#L50)

**Calculation of the slices.** The slice operator is continuous and linear, so it commutes with the Bochner integral. The slice identity turns $R(k(b))$ into the inverse Fourier factor $e^{2\pi i\operatorname{Re}(\bar b\cdot x)}$. For almost every $y$ the established integrability allows Fourier inversion in $b$, giving the slice of $G_y(x)$. On this slice $R(A(x)y)$ acts by $R(U(x)y)$ in the smaller model. The vacuum contributes $e^{-\|x\|^2}$, cancelling the exponential in $d(x)$. The remaining integral in $y$, with the conjugate of the negative principal minor, is the expansion of the real Weil operator for $U(x)$. Its value is $\tau(x)\omega_0(U(x))\xi$. This calculation holds for every $x$. [Lean source · Fourier inversion, the slice identity and the Weil integral](/?file=src%2FLib%2FWeil%2FMixedModel%2FRapidSections.lean&view=source&end=49#L37)

[Lean source](/?file=src%2FLib%2FWeil%2FMixedModel%2FRapidSections.lean&view=source&end=75#L15)
