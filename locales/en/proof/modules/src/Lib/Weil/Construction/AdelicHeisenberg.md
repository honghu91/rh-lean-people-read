# The adelic vacuum function and Heisenberg character

Let $E$ be a CM number field with Weil data, with $j\in E$ satisfying $\bar j=-j$, $c_0\in E$ satisfying $c_0+\bar c_0=1$, and a normalized finite idèle $\alpha$. Write $\psi$ and $\psi_f$ for the global and finite additive characters. The components of a vector $x$ at infinity and at the finite adeles are denoted by $x_v$ and $x_f$.

### L14 vacuumFn

The vacuum function is the product of a Gaussian, the indicator of the finite integral lattice and a finite quadratic phase.

$$
e(x)=\exp\!\left(-\pi\sum_{i,v\mid\infty}\Im\Phi_v(j)\,|x_{i,v}|^2\right)
\mathbf 1_{\alpha\widehat{\mathcal O}_E^n}(x_f)\,
\psi_f\!\left(\frac{c_0j}{2}\sum_i\overline{x_{i,f}}x_{i,f}\right).
$$

The indicator requires each $\alpha^{-1}x_{i,f}$ to be integral. Changing variables separately in the coordinates at infinity and at the finite adeles writes the vacuum as a product of the real vacuum and the normalized finite vacuum. [Vacuum under the adelic decomposition](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FAdelicSum.lean#l254-adelicsum) · [Lean source · Infinite factor, finite support and phase](/?file=src%2FLib%2FWeil%2FConstruction%2FAdelicHeisenberg.lean&view=source&end=16#L12)

### L20 adelicHeis

Let $\varepsilon_s$ be the standard adelic form. It is $\operatorname{diag}(s_i)$ at the infinite places and the identity at the finite places. The bicharacter is

$$
\beta(x,y)=\psi\!\left(\frac j2\,y^*\varepsilon_s x\right).
$$

By additivity of the Hermitian form and the additive character, $\beta$ turns sums into products in either variable. For $x=y$, the argument $a=(j/2)x^*\varepsilon_s x$ satisfies $\bar a=-a$. The identity $\psi(a)=\psi((a+\bar a)/2)$ gives $\beta(x,x)=1$. The character is continuous and circle-valued, and the matrix pairing is continuous. This gives the Heisenberg datum. [Infinite and finite components of the standard adelic form](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l126-stdform) · [Conjugation-averaging identity for the global additive character](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleSelfDual.lean#l20-stdaddchar_half) · [Lean source · Bicharacter and diagonal identity](/?file=src%2FLib%2FWeil%2FConstruction%2FAdelicHeisenberg.lean&view=source&end=24#L18)
