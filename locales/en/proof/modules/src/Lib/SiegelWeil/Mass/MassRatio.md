# The ratio of consecutive masses from a norm-one vector count

Let $E$ be a CM field with the required Weil data, let $f$ be its number of infinite places, and let $d_E$ be its root discriminant. Write $M_j=\operatorname{mass}(E,j)$. Express $M_{j+1}/M_j$ through a Gauss-sum integral over the finite adeles and bound the error relative to the main term. [Precise bound for the ratio of consecutive masses](#l21-abs_log_mass_ratio_sub_le)

The class-sum identity for norm-one vectors compares the orbit and stabilizer of a basis vector. [The class sum of norm-one vectors equals the mass in one lower rank](/proof/notes?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean#l192-classsum_card_norm_one_eq_mass)

The mixed-model character projection and the Siegel–Weil average give the integral formula for the class sum. [Siegel's formula for one vector](/proof/notes?file=src%2FLib%2FSiegelWeil%2FOneVector%2FOneVector.lean#l41-classsum_norm_eq)

## The ratio of consecutive masses

### L21 abs_log_mass_ratio_sub_le

Suppose the natural numbers satisfy $8f\le2^u$ and $j\ge4u+12$. Put $n=j+1$, $\mathcal O=\widehat{\mathcal O}_E$, and $V=\operatorname{vol}(\mathcal O)$. For a self-conjugate finite adele $z$, define

$$
F(z)=\int_{\mathcal O^n}
\psi_f\!\left(\tfrac12 z(\bar x\cdot x-1)\right)\,dx .
$$

Apply Siegel's formula for norm-one vectors to the indicator of the standard integral lattice. The indicator is invariant under the lattice stabilizer. Each class on the left contributes its count of rational vectors of norm $1$, weighted by the reciprocal of the order of its stabilizer. This class sum is the mass in rank $j$. The constant function has class sum equal to the mass in rank $j+1$. Hence

$$
M_j=M_{j+1}\,|D_E|^{1/4}
\left(\frac{\pi^{j+1}}{j!}\right)^f \int F(z)\,dz .
$$

[Siegel's formula for one vector](/proof/notes?file=src%2FLib%2FSiegelWeil%2FOneVector%2FOneVector.lean#l41-classsum_norm_eq) · [Class sum of norm-one vectors](/proof/notes?file=src%2FLib%2FAdelic%2FTransference%2FMassBasic.lean#l182-classsum_stdratpoints_eq_mass "Starts at the first subsection for these definitions or lemmas") · [Lean source · Substitute the indicator of the standard lattice](/?file=src%2FLib%2FSiegelWeil%2FMass%2FMassRatio.lean&view=source&end=33#L24)

Let $\mathfrak C$ be the additive group of self-conjugate finite adeles satisfying $\psi_f(zy)=1$ for every $y\in\mathcal O$, and normalize Haar measure to give it mass $1$. For $z\in\mathfrak C$, take an integral element $\tau$ of relative trace one. For $x\in\mathcal O^n$, the element $a=z\tau(\bar x\cdot x-1)$ satisfies $a+\bar a=z(\bar x\cdot x-1)$. The half-trace identity for the finite character makes the integrand $\psi_f(a)=1$, since $\tau(\bar x\cdot x-1)$ is integral. Thus $F(z)=V^n$ throughout $\mathfrak C$. [The half-trace identity for the finite additive character](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleSelfDual.lean#l17-%CF%88f_half) · [Measure normalization for the codifferent](/proof/notes?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean#l40-volume_codifferent) · [Lean source · Compute the main contribution](/?file=src%2FLib%2FSiegelWeil%2FMass%2FMassRatio.lean&view=source&end=38#L34)

Take $\mu=2u+5$. Since $[E:\mathbb Q]=2f\le2^u$, the ideal zeta sum for the integral adeles satisfies $\zeta_{\mathcal O}(\mu)\le1+2^{-(u+1)}\le2$. Also $n\ge2(\mu+1)$. The Gauss-sum estimate gives $\int|F|\le \zeta_{\mathcal O}(\mu)V^n$, so $F$ is integrable. Subtract the known integral over $\mathfrak C$ to obtain

$$
\int F=V^n(1+\epsilon),\qquad
|\epsilon|\le V^{-n}\int_{\mathfrak C^{\mathrm c}}|F(z)|\,dz\le2^{-(u+1)}.
$$

[Bound on the ideal zeta sum](/proof/notes?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean#l111-idealzeta_intadeles_pow_le) · [Integral bound for the Gauss sum](/proof/notes?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean#l73-lintegral_gauss_sum_le_idealzeta) · [Lean source · Subtract the main integral and bound the remainder](/?file=src%2FLib%2FSiegelWeil%2FMass%2FMassRatio.lean&view=source&end=47#L39)

Take absolute values in the mass identity. Substitute $V=(d_E/2)^{-f}$ and $|D_E|^{1/4}=d_E^{f/2}$ and simplify to obtain

$$
\frac{M_{j+1}}{M_j}
=\left(\frac{d_E^{j+1/2}\,j!}{(2\pi)^{j+1}}\right)^f |1+\epsilon|^{-1}.
$$

All masses are positive. From $1-|\epsilon|\le |1+\epsilon|\le1+|\epsilon|$ and $|\epsilon|\le1/2$, the logarithm satisfies $\bigl|\log|1+\epsilon|\bigr|\le2|\epsilon|\le2/2^u$. Thus the logarithm of the mass ratio differs from the logarithm of its main term by at most $2/2^u$. These bounds can be summed over consecutive ranks. [Volume of the integral adeles](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean#l156-vol%C3%B4_eq) · [Lean source · Insert the volume, simplify the powers, and take logarithms](/?file=src%2FLib%2FSiegelWeil%2FMass%2FMassRatio.lean&view=source&end=48#L42)

[Lean source](/?file=src%2FLib%2FSiegelWeil%2FMass%2FMassRatio.lean&view=source&end=48#L21)
