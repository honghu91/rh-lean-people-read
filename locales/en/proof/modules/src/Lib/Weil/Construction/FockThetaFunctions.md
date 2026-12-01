# Reconstructing entire theta functions from finite Weil vectors

Let $V$ be the standard positive-definite space, $f$ the number of infinite places and $n$ the rank. Put $\Lambda=\widehat{\mathcal O}_E^n$, and write $x_\gamma$ for the finite coordinates of a rational vector $\gamma$ and $r_\gamma$ for its Fock coordinates. Use $B(r,z)=\bar r\cdot z$. [Definition of the finite coordinates](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FConjugateJetDefs.lean#l17-finiteimage) · [Theta functions and Gaussian normalization](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FEntireTheta.lean#l18-spaceentiretheta)

### L19 realImage

Embed $\gamma$ diagonally into the adeles and use the archimedean Fock normalization. At $(w,i)$ the coordinate is $r_\gamma(w,i)=\sqrt{2\pi\operatorname{Im}\Phi_w(\jmath)}\,\Phi_w(\gamma_i)$. [Definition of the archimedean scales](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l33-realcoord) · [Lean source · Apply the Fock coordinates to a rational vector](/?file=src%2FLib%2FWeil%2FConstruction%2FFockThetaFunctions.lean&view=source&end=19#L17)

### L25 denseRange_finiteImage

The diagonal image of $E$ is dense in the finite adeles. Multiplication by $\alpha^{-1}$ is a homeomorphism, so the resulting finite image remains dense in each coordinate. Taking the finite product shows that the finite image of $E^n$ is dense in the space of finite adelic vectors. [Lean source · Combine the dense diagonal embedding with idele multiplication in each coordinate](/?file=src%2FLib%2FWeil%2FConstruction%2FFockThetaFunctions.lean&view=source&end=26#L25)

### L32 exists_finiteImage_approx

Fix a finite vector $F$ and finite coordinates $x$. The coset $x+\Lambda$ is an open neighborhood. The finite Heisenberg translation of $F$ is locally constant, so the locus where the translation equals $\varrho(\operatorname{finVec}x)F$ is also an open neighborhood of $x$. Their intersection meets the dense finite image. Choose $x_\gamma$ there to get both $x_\gamma-x\in\Lambda$ and the required equality of translated vectors. [Local constancy of translations of finite vectors](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFinitePart.lean#l36-spaceislocallyconstant_rho_finvec) · [Lean source · Apply density in the intersection of two open neighborhoods](/?file=src%2FLib%2FWeil%2FConstruction%2FFockThetaFunctions.lean&view=source&end=35#L32)

### L37 vecAtPoint_eq_adelicSum

The standard space has the identity frame, so its adelic coordinates on a rational vector are the diagonal embedding. Multiplying $r_\gamma$ and $x_\gamma$ by their archimedean and finite scales and assembling the adele recovers that embedding. [Lean source · Compare the two summands of the adelic vector](/?file=src%2FLib%2FWeil%2FConstruction%2FFockThetaFunctions.lean&view=source&end=38#L37)

### L43 entireTheta_translate_finiteImage

Put $R_x=\varrho(\operatorname{finVec}x)$ and let $\Theta_F(y)$ be the theta section divided by $e^{-\|y\|^2/2}$. In evaluating $\Theta_{R_{x_\gamma}F}(y)$, the Heisenberg cross factor between the real and finite vectors is $1$. Join the finite shift with $r_\gamma$ to form a rational shift. Rational quasiperiodicity then returns the evaluation to $y-r_\gamma$. The archimedean phase is $\exp((B(r_\gamma,y)-B(y,r_\gamma))/2)$. The Gaussian ratio is $\exp(\operatorname{Re}B(r_\gamma,y)-\|r_\gamma\|^2/2)$. Their product gives

$$
\Theta_{R_{x_\gamma}F}(y)
=\exp\!\left(B(r_\gamma,y)-\tfrac12\|r_\gamma\|^2\right)
\Theta_F(y-r_\gamma)
= (U_{-r_\gamma}\Theta_F)(y),
$$

Here $U$ denotes complex theta translation. [Quasiperiodicity under rational translations](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l175-spaceapply_vecatpoint_add) · [Lean source · Combine the finite translation, archimedean phase and Gaussian ratio](/?file=src%2FLib%2FWeil%2FConstruction%2FFockThetaFunctions.lean&view=source&end=48#L40)

### L55 semichar_finiteImage

Let $c_0$ be the integral Weil datum satisfying $c_0+\bar c_0=1$, and let $b$ multiply the coordinates at each infinite place by $\overline{\Phi_w(c_0)}$. The global adelic Heisenberg factor on the two rational vectors $c_0\gamma,\gamma$ is $1$. The finite factor is $\psi_0(\tfrac12 c_0\,\overline{x_\gamma}\cdot x_\gamma)$, the semicharacter $\operatorname{sc}(x_\gamma)$. The infinite factor is

$$
\exp\!\left(\tfrac12(B(r_\gamma,c_0r_\gamma)-B(c_0r_\gamma,r_\gamma))\right)
=\exp\!\big(\pi i E_B(b(-r_\gamma),-r_\gamma)\big),
$$

Here $c_0$ acts through its embeddings at the infinite places and $E_B$ is the Riemann form. The factor is the canonical multiplier $\chi(-r_\gamma)$, so $\operatorname{sc}(x_\gamma)=\chi(-r_\gamma)^{-1}$. [The global adelic factor on rational pairs is $1$](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean#l189-spacebeta_vecatpoint_eq_one) · [Lean source · Expand the real and finite factors and the canonical multiplier](/?file=src%2FLib%2FWeil%2FConstruction%2FFockThetaFunctions.lean&view=source&end=59#L52)

### L64 Space.exists_entireTheta_eq

Let $d$ be integral at the finite places with $d\bar d=N\in\mathbb N_{>0}$. Assume the entire function $S$ is fixed by normalized theta translation by $-r_{\bar d\gamma}$ whenever $x_\gamma\in\Lambda$. We construct a finite vector $F$ with $\Theta_F=S$ and give the vacuum orthogonality expansion of $F$.

**The vacuum gives a positively polarized theta space.** The map $T:F\mapsto\Theta_F$ is complex-linear and injective, because a Weil vector whose real section vanishes is zero. Take the full lattice

$$
L=\{-r_{\bar d\gamma}:x_\gamma\in\Lambda\}.
$$

This is a full real lattice obtained from a number field lattice by invertible coordinate rescaling. The vacuum $v_0$ has nonzero holomorphic image. Because $\bar d$ is integral, normalized finite Heisenberg translations coming from the lattice fix the vacuum. The product formula for the semicharacter transfers the invariance to the infinite component, so $Tv_0$ satisfies $U_a(Tv_0)=\chi(a)Tv_0$ for $a\in L$. The composition law for translations on the nonzero vector $Tv_0$ yields the Appell–Humbert semicharacter relation for $\chi$ on $L$. The standard positive Hermitian form $B$ gives the positive Riemann form. [Injectivity of the real section](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FEntireTheta.lean#l22-spaceeq_zero_of_realvec) · [Integral finite translations fix the vacuum](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l131-spacefinheisop_vacelem) · [Lean source · Construct the period lattice and its nonzero theta vector](/?file=src%2FLib%2FWeil%2FConstruction%2FFockThetaFunctions.lean&view=source&end=87#L68)

**Finite coordinates of dual-lattice translations.** For $a\in L^\vee$ some nonzero integer multiple $m a$ belongs to $L$. Divisibility of $E^n$ by $m$ therefore gives $\gamma_a$ with $a=-r_{\gamma_a}$. Put $x_a=x_{\gamma_a}$. The operator $U_a$ preserves the theta space and $U_l$ for $l\in L$ acts on it by the scalar $\chi(l)$, so the two commute on $Tv_0$. Transfer this to the finite translations and take $l=-r_{\bar d\gamma}$ with $x_\gamma\in\Lambda$. The finite Heisenberg commutator is

$$
\psi_0\big(\overline{x_\gamma}\cdot d x_a\big)=1.
$$

The finite translation differs from its normalized version by a nonzero scalar, and a translated vacuum is nonzero. The rational finite image is dense in the open lattice $\Lambda$, so continuity extends the identity to all vectors of $\Lambda$. Self-duality of the finite lattice gives $d x_a\in\Lambda$. [Commutator of finite translations](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l111-spacefinheisop_comm) · [Self-duality of the integral lattice](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean#l62-stdlatticemem_stdlattice_iff_psi%E2%82%80) · [Lean source · Use dual lattice representatives and the commutator to obtain finite integrality](/?file=src%2FLib%2FWeil%2FConstruction%2FFockThetaFunctions.lean&view=source&end=97#L88)

**Find a preimage in the finite model.** The normalized translation condition is equivalent to membership of $S$ in the theta space for $(L,B,\chi)$. By irreducibility for the positively polarized theta group, dual-lattice translations of $Tv_0$ span this space. Each translation is the image under $T$ of $R_{x_a}v_0$ in the finite part. Thus the entire space lies in the image of the finite part under $T$, giving $F$ with $TF=S$. [Dual-lattice translations span the positively polarized theta space](/proof/notes?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean#l204-isappellhumbertthetaspace_le_of_thetashift_mem) · [Lean source · Take a finite preimage of $S$](/?file=src%2FLib%2FWeil%2FConstruction%2FFockThetaFunctions.lean&view=source&end=101#L98)

**Transfer theta group orthogonality to the finite model.** Choose representatives for $J=L^\vee/N L^\vee$, of cardinality $N^{2fn}$ because the real lattice has rank $2fn$. For any $a\in L^\vee$, we have $N a=-r_{\bar d d\gamma_a}\in L$ by $d x_a\in\Lambda$. Thus translation by a dual-lattice element permutes the representatives of $J$ up to elements of $L$. Apply theta group orthogonality to $Tv_0,TF$, writing $m=\sqrt{[L^\vee:L]}$ for its integral value, to obtain

$$
m\sum_{a\in J} (U_{-a}TF)(z)(U_aTv_0)(w)
=|J|\,(Tv_0)(z)(TF)(w).
$$

First fix $z$. Use the finite translation identities and injectivity of $T$ to cancel the instance of $T$ in the variable $w$, then apply an arbitrary linear functional $\ell$ to the resulting Weil vectors. Injectivity of $T$ in the variable $z$ gives

$$
\sum_{a\in J} m\,\ell(R_{x_a}v_0) R_{-x_a}F
=|J|\ell(F)v_0.
$$

Together with integrality of each $d x_a$ and the value of $|J|$, this gives the required vacuum expansion. [Conditions for a vacuum expansion](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FConjugateJetDefs.lean#l30-spacevacuumexpansion) · [Schur orthogonality for the theta group](/proof/notes?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean#l209-isappellhumbertsum_shift_mul_shift) · [Lean source · Verify the representatives and use injectivity twice](/?file=src%2FLib%2FWeil%2FConstruction%2FFockThetaFunctions.lean&view=source&end=112#L102)

[Lean source](/?file=src%2FLib%2FWeil%2FConstruction%2FFockThetaFunctions.lean&view=source&end=112#L64)
