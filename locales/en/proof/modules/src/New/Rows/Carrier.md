# Theta kernel exchange and the common carrier

First take the character of a square block out of the period. Then apply exchange in complementary ranks to express the class sums in a proportion governed by two products of Hecke $L$-values. At the specified ranks and determinant weights, the class sums for the twists lie on the line spanned by a single carrier form. [Definition of the carrier](/proof/notes?file=src%2FNew%2FRows%2FStackedDeterminants.lean#l289-carrierform) · [Exchange in complementary ranks](/proof/notes?file=src%2FNew%2FExchange%2FExchangeTheorem.lean#l16-exchange_theorem)

### L42 isRapid_modKernel

Assume that the modulus has nonempty support and each matrix $y$ with finite datum $\Psi(y)\ne0$ has a left inverse. For any desired decay exponent, apply the decay theorem for modulus data to $\Psi$. The polynomial Fock vector has finite weighted norms, so for a fixed target point $h$ the theorem bounds the source variable $g$ by the corresponding negative power of height. The bound holds at every exponent, giving rapid decay. [Lean source · Using the finite support condition and the weighted Fock norms](/?file=src%2FNew%2FRows%2FCarrier.lean&view=source&end=45#L42)

### L52 explicit_matching_of_sum

Let the tame character reduce to $\chi$ and the auxiliary kernel modulus $\mathfrak n$ divide $\mathfrak m$. Write $H=\mathrm{GL}_b(\mathcal O/\mathfrak n)$. Pull back $f$ modulo $\mathfrak n$ to modulus $\mathfrak m$. Use the following row-block datum in the direct sum kernel.

$$
\Psi_0(y)=\chi(\det y_1)\,f(y_2\bmod\mathfrak n).
$$

When the value is nonzero, $y_1$ is invertible and appending a zero block to its inverse gives a left inverse for $y$. L42 gives convergence. Lift each element of $H$ to the compact group. Sum the right translates of $\Psi_0$ weighted by the inverse determinant character of the lift to form $\Psi_{\mathrm{av}}$. The finite Weil translation formula cancels these weights. Change variables in the quotient integral to see that every summand has the same integral, so the sum contributes the factor $|H|$. [Lean source · Rapid decay and translation of cosets](/?file=src%2FNew%2FRows%2FCarrier.lean&view=source&end=70#L60)

The datum on the other side paired with $\Psi_{\mathrm{av}}$ is

$$
\Phi(x_1,x_2)
=\chi(\det x_2)
\sum_{k\in H}f\bigl((x_2^{-1}x_1\bmod\mathfrak n)k\bigr).
$$

This is the block matching relation. For invertible $x_2$ it follows by reindexing the sum over the finite group. In the noninvertible case the character makes the term zero. By the assumed identity for matching kernels, the integral is $\kappa'\sum_u K(\Phi,h,u)$. On the direct sum side, the original kernel factors by the product formula for the two blocks. Weight the first kernel by $\kappa\,\Xi(h)$ and take the class sum in $h$, giving $F$ by hypothesis. Exchange the finite class sums and move them outside the integral to obtain

$$
\frac{\kappa\kappa'}{|H|}
\sum_u\sum_h\Xi(h)K(\Phi,h,u)
=\int F(x)\theta[f,P](x,g)\,dx .
$$

[Block matching formula](/proof/notes?file=src%2FNew%2FExchange%2FBlockPartners.lean#l94-partner_block) · [Lean source · Combining the class sums and the period](/?file=src%2FNew%2FRows%2FCarrier.lean&view=source&end=75#L66)

[Lean source](/?file=src%2FNew%2FRows%2FCarrier.lean&view=source&end=75#L52)

### L80 stdClassSum_rowStabilizer_eq

Let $H$ be the residual matrix subgroup fixing the complementary columns and stabilizing $w$. The function $F$ is left invariant under $H$. Write the class sum at level $H$ as a quotient integral and decompose at maximal compact level over representatives modulo $H$. The number of cosets compensates for the change in normalization by the level index. The archimedean vector is fixed by the definite unitary group, so the archimedean change from the rational representatives leaves this integral unchanged. [Lean source · Level index, rational invariance, and coset decomposition](/?file=src%2FNew%2FRows%2FCarrier.lean&view=source&end=95#L77)

By the finite right-translation formula, the coset $\bar k H$ replaces the block input by $\bar k^{-1}(x_1,x_2)$ and contributes $\chi(\det\bar k)$. The product of the column datum with the complementary-column indicator is nonzero only when $\bar k^{-1}x_2\in H$. For invertible $x_2$ exactly one coset satisfies this condition. Its character factors give $\chi(\det x_2)$ and the argument of $F$ is $(\bar k^{-1}x_2)^{-1}\bar k^{-1}x_1=x_2^{-1}x_1$. For noninvertible $x_2$, all the summands vanish and $\chi(\det x_2)=0$. Hence the coset sum gives $\chi(\det x_2)F(x_2^{-1}x_1)$ at maximal compact level. [How the column datum restricts to the stabilizer](/proof/notes?file=src%2FNew%2FRows%2FPartnerCut.lean#l33-columndatum_mul_ite_eq) · [Lean source · Pointwise comparison on the residual matrices](/?file=src%2FNew%2FRows%2FCarrier.lean&view=source&end=103#L96)

[Lean source](/?file=src%2FNew%2FRows%2FCarrier.lean&view=source&end=103#L80)

### L112 explicit_matching

Let $W,V'$ each have $|l|$ negative signs. The other side is definite of rank $\operatorname{rk}V'+2d$. The two side ranks sum to $\operatorname{rk}W$, with $\operatorname{rk}W\ge2|l|+2$. Let the tame character $\alpha$ have weight $\gamma_\tau=|l|-|\iota(\tau)|$. The character $\nu=\alpha^{-1}\upsilon^{\operatorname{rk}V'+d}$ has weight $\operatorname{rk}W/2-\gamma_\tau$, satisfying the weight inequality for exchange in complementary ranks. Choose $Q_0$ by archimedean matching, then use exchange to obtain a rapidly decreasing vector $v$ on the definite side. This vector is independent of $\alpha$. For each $\alpha$ the exchange theorem gives a nonzero $c_{\rm ex}$ whose squared modulus is a fixed constant times $\mathrm{lValueProd}(\nu,d)$. [Exchange theorem in complementary ranks](/proof/notes?file=src%2FNew%2FExchange%2FExchangeTheorem.lean#l16-exchange_theorem) · [Archimedean matching](/proof/notes?file=src%2FNew%2FRows%2FRealMatching.lean#l61-real_matching) · [Lean source · Ranks, weights, and the exchange constant](/?file=src%2FNew%2FRows%2FCarrier.lean&view=source&end=126#L105)

Take the definite-side theta integrals and their archimedean right translates as the continuous functionals $\ell_x$. For the polynomial functional $\ell'$ take the integral on the other side times $c_{\rm ex}$. The matching data give compatibility of the functionals. The datum on the other side is supported on matrices with left inverses, so the integrals of polynomial vectors converge. Archimedean matching replaces $v$ by the stacked vector for any $\eta$, with proportionality factor $\kappa(v)$ and the matching polynomial on the other side. Divide by $c_{\rm ex}$ to obtain $c=\kappa(v)/c_{\rm ex}$ with squared modulus $C/\mathrm{lValueProd}(\nu,d)$. Since $v$ is fixed, $C$ is independent of the choice of tame character, and $C=0$ is allowed. [Lean source · Functionals, convergence, and matching](/?file=src%2FNew%2FRows%2FCarrier.lean&view=source&end=137#L127)

Finally the stacked vector on the definite side is invariant under that side's archimedean group. At the finite places, the determinant character in the matching datum cancels the Weil translation factor, so the integral becomes a class sum at maximal compact level. The character-twisting identity for the kernel replaces the trivial character by an arbitrary $\beta$ and gives the characters $\alpha/\beta,\alpha$ on the other side. This yields the two expressions in the claim. [Lean source · Class sum on the definite side and change of characters](/?file=src%2FNew%2FRows%2FCarrier.lean&view=source&end=146#L138)

[Lean source](/?file=src%2FNew%2FRows%2FCarrier.lean&view=source&end=146#L112)

### L159 stdClassSum_det_modKernel_eq

Let $m>0$ be even. In L112 set $W=I_m$, $V'=0$, $d=m/2$, take the negative block empty and $|\iota(\tau)|=c_\tau$. The stacked polynomial on the definite side reduces to the full determinant at each place raised to the power $c_\tau$. Choose block matching data giving $\chi\circ\det$ as the finite datum on that side. The other side has no matrix entries and no polynomial variables, so its theta kernel is $1$. Its integral is the positive volume of the quotient for the zero space. Divide the exchange constant by that volume, with the same normalization in its squared modulus. This gives $\gamma\sum_h\theta(g,h)=1$ with

$$
|\gamma|^2=C/\mathrm{lValueProd}(\alpha^{-1}\upsilon^{m/2},m/2).
$$

The identity also gives nonvanishing of the class sum and of $\gamma$. [Lean source · The zero space and division by its volume](/?file=src%2FNew%2FRows%2FCarrier.lean&view=source&end=171#L154)

### L178 stdClassSum_carrierXi_eq_carrierForm

Let $m>0$ be even and let $c$ be a tame character of weight zero. Apply L159 to $c^{-1}$ with degree zero. The normalization $\gamma_1$ has squared modulus with denominator $\mathrm{lValueProd}(c\upsilon^{m/2},m/2)$. Conjugate the constant identity and replace one side by the negative-definite space $I_m^-$. Besides $\overline{\gamma_1}$, negating the kernel introduces a unit-modulus constant and a power of $\chi(\mathrm{normNegOne})$. The resulting definite-side constant period is the one required in L52. [Negating a kernel and conjugating the datum](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean#l105-exists_modkernel_neg_left) · [Lean source · The first normalization](/?file=src%2FNew%2FRows%2FCarrier.lean&view=source&end=195#L182)

Next use L112 with $W=I_m\oplus$ the carrier space, $V'=I_m^-$, $d=m$, and $\alpha=c\upsilon^m$, and with no stacked factors. The matching polynomial is the determinant of the negative-negative block to power $2m$. The squared modulus of the second normalization $\gamma_2$ has denominator $\mathrm{lValueProd}(c^{-1}\upsilon^m,m)$. In L52 take $\mathfrak n$ to be the unit modulus and $f=1$, so the group in the average has order one. The product decomposition of the kernel on the source direct sum identifies one block's class sum with $\mathrm{carrierXi}$ and the other block's datum with $\chi\circ\det$. Combining the two normalizations gives

$$
\gamma\sum_h\mathrm{carrierXi}(h)\,
\theta_{\upsilon^m,c}[\chi\circ\det,1](x,h)
=\mathrm{carrierForm}(x).
$$

The scalar $\gamma=\gamma_2\overline{\gamma_1}$ includes the unit-modulus correction for negation. Its squared modulus multiplies the two factors involving products of $L$-values, as claimed. [Lean source · Composing the matching identities and factoring the source kernel](/?file=src%2FNew%2FRows%2FCarrier.lean&view=source&end=199#L187)

[Lean source](/?file=src%2FNew%2FRows%2FCarrier.lean&view=source&end=199#L178)
