# A one-sided Siegel formula and sieve system at the finite places

Let $T$ be a finite conjugation-stable set of places, $A=\prod_{w\in T}E_w$, and $R$ its integral ring. We bound a weighted sum over finitely many rational vectors by a quadric integral, then bound the global amplitude sum by the finite top-level kernel. Write $n=o+1$, $k=|\kappa|$, and $f=|\Sigma_\infty(E)|$. [The finite lattice level and tail vector](/proof/notes?file=src%2FNew%2FFilling%2FStandardLevel.lean) · [Finite correlation tensors and the top-level kernel](/proof/notes?file=src%2FNew%2FFilling%2FTopFloor.lean)

Multiply the finite sieve by the archimedean band bounds. The one-sided Poisson inequality then treats the common coordinates in succession. [Coordinatewise adelic sieve](/proof/notes?file=src%2FNew%2FFilling%2FGlobalSieve.lean#l172-fillingsieve)

## From rational vector sums to local quadric integrals

### L16 Filling.exists_step_function

Let $H\le\mathrm{GL}_r(R)$ and let $s$ be a finite index set. For each $z\in s$, assume $f\ge c_z$ on every $H$-orbit of a point in a neighborhood of $p_z$. Choose a sufficiently small unit $u$ of $A$ such that each $p_z+uR^r$ lies in its neighborhood and all these boxes lie in $u^{-1}R^r$. Such $u$ exists by compactness of the integral vector ball, finiteness of the index set, and the existence of units of $A$ arbitrarily close to zero. [Lean source · Choose a common radius and compact support](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=24#L13)

Let $\Phi(x)$ be the maximum of the $c_z$ for which $Hx\cap(p_z+uR^r)\ne\varnothing$, with zero for the empty set. The orbit condition gives $\Phi\le f$, and the identity gives $\Phi(p_z)\ge c_z$. Since $H$ preserves $uR^r$ and $u^{-1}R^r$, this function is invariant by translation in $uR^r$ and supported in the compact box $u^{-1}R^r$. The orbit definition also gives $H$-invariance. [Lean source · Define the step function by orbit intersections with the boxes](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=33#L25)

[Lean source](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=33#L16)

### L47 Filling.IsFillingLevel.siegel_sum_le_lintegral_quadric

Suppose $|\Phi_v(t)|^2>N^2$ at every archimedean place. Put $\beta=(t\bar t-N^2)/N$. The element $\beta$ is self-adjoint and totally positive. Take finitely many $(c,y)$ with $y^*y=\beta$ and class-lattice coordinate $x=c.\mathrm{out}^{-1}y$ integral outside $T$. Assume the target function is at least the specified weight $c_{(c,y)}$ on neighborhoods of the corresponding tail vectors and on their $\mathcal H\cap K_T(g)$ orbits. Let $W$ be the sum of the weights. The preceding lemma gives a compactly supported step function $\Psi$ with $\Psi\le f_{\mathrm{target}}$ attaining the required lower bound at each selected tail vector. [Lean source · Define the positive norm parameter and choose a step function](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=64#L43)

Pull $\Psi$ back to finite adelic vectors. Define $\Phi_0(x)$ by $\Psi(\mathrm{tail}(\pi_T,t_T,x_T))$ times the indicator of integrality outside $T$. This is locally constant and compactly supported because the compact tail support bounds the coordinates in $T$ and the coordinates outside $T$ lie in the integral lattice. The column level acts through $\mathcal H\cap K_T(g)$ at $T$ and preserves the integral lattice outside $T$, so it fixes $\Phi_0$. Apply the one-vector Siegel formula to the class sum for norm $\beta$. Freeness of the column level gives stabilizer weights one. Write

$$
C_\beta=|\mathcal C|\Delta_E^{1/4}
\prod_v\frac{\pi^k}{(k-1)!}\,\Phi_v(\beta)^{k-1}.
$$

The class sum is $C_\beta\int F(z)\,dz$, where $F(z)$ is the integral of $\Phi_0(x)$ against $\psi_f(z(x^*x-\beta)/2)$ for self-adjoint finite adelic $z$. The bounds for $\Phi_0$ at the specified vectors make the class sum at least $W$. [One-vector Siegel formula and its constant](/proof/notes?file=src%2FLib%2FSiegelWeil%2FOneVector%2FOneVector.lean#l41-classsum_norm_eq) · [Lean source · Check Schwartz–Bruhat and level conditions and take the class sum](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=91#L65)

For $W=0$ the conclusion is immediate. Otherwise $F$ is integrable. Set $r_0=(1+b^{-6})/(1+2^{-n})>1$, so $W<r_0 C_\beta|\int F|$. For $\tau$ near $t_T$ put $a(\tau)=\tau\bar\tau/N-N-\beta_T$, which tends to zero. Multiply $F(z)$ by $\psi_f(-z\,\operatorname{ext}_T a(\tau)/2)$ and restrict integration to $\operatorname{codiff}(M)$. As $(M,\tau)\to(0,t_T)$, the character tends to one and any fixed $z$ eventually lies in the codifferent set. Dominated convergence with $|F|$ makes the absolute value tend to $|\int F|$. In a common neighborhood this absolute value times $r_0 C_\beta$ still exceeds $W$. Shrink $L$ so that for $\tau\in t_T+L$, translation of the tail parameter from $t_T$ to $\tau$ leaves $\Psi$ unchanged. [Lean source · Truncate the codifferent integral and preserve the strict bound by dominated convergence](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=113#L82)

Fix a sufficiently small clopen $L$ and let $\Psi_L$ be $\Psi$ times the indicator of $h(z,e)\in t_T+L$. It is continuous and compactly supported. Take any $a_0>\int\Psi_L\,d\mu_{-N}$. In the preceding common neighborhood choose a nonzero rational integer $M$ with $M R$ small enough to apply the thin-neighborhood estimate for the quadric to $\Psi_L$. Fourier orthogonality makes the absolute value of the character integral over the codifferent equal its volume times the integral of $\Phi_0$ over the vectors satisfying

$$
(x^*x-\beta-\operatorname{ext}_T a(\tau))/M\in\widehat{\mathcal O}
$$

Integrating out the coordinates outside $T$ gives a finite factor $v_M$. The remaining local condition is $y_T^*y_T-\tau\bar\tau/N+N\in M R$. Thus the self-pairing of the current tail vector is in the prescribed thin neighborhood of $-N$. [Finite Fourier orthogonality over a codifferent](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean#l309-enorm_integral_codifferent) · [Split the vector integral inside and outside $T$](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean#l330-integralplacemass_near_quadric_off_places_le) · [Lean source · Choose the common thin neighborhood and apply Fourier orthogonality](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=142#L117)

Integrate over $\tau\in t_T+L$. The parameter translation preserves the step function, so the estimate for the thin neighborhood applied to $\Psi_L$ gives

$$
W\,\operatorname{vol}(L)\le
r_0 C_\beta\,\operatorname{vol}(\operatorname{codiff}(M))\,v_M\,
\mathrm{md}(\pi_T)\nu(\delta M R)\,a_0 .
$$

The estimate for the remaining finite-place density bounds $\operatorname{vol}(\operatorname{codiff}(M))v_M\nu(\delta M R)$ by $\zeta_{\widehat{\mathcal O}}(3o+5)\operatorname{vol}(\widehat{\mathcal O})^k$. The field degree and rank conditions bound the zeta factor by $1+2^{-n}$, cancelling the denominator of $r_0$. Since $\mathrm{md}(\pi_T)=N^{-f}$ and $\prod_v\Phi_v(\beta)^{k-1}=N^{-f(k-1)}G$ with $G=(\prod_v(|\Phi_v(t)|^2-N^2))^{k-1}$, the constant is $(1+b^{-6})|\mathcal C|c_*G$. Let $a_0$ decrease to the quadric integral and use $\Psi\le f_{\mathrm{target}}$ to obtain the one-sided inequality. [Continuity and Jacobian for the thin quadric region of tail vectors](/proof/notes?file=src%2FNew%2FFilling%2FStandardLevel.lean#l40-hyperbolicbasiseventually_mass_near_quadric_le) · [Upper bound for ideal zeta](/proof/notes?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean#l111-idealzeta_intadeles_pow_le) · [Lean source · Take the limit and combine the constants](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=148#L114)

[Lean source](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=148#L47)

## Bound the amplitude blocks by the finite top-level kernel

### L156 Filling.IsFillingLevel.sum_blocks_le_topKernel

Take distinct tuples $(c_i,c_i',\bar n_i,\gamma_i)$ with $\gamma_i$ in the top-level group and $h(z,\gamma_i z)=t$ for every $i$. Write $A_i(p)$ for the global cut amplitudes for the Weyl parameters and $Y_i=r^2\|\sum_p A_i(p)\|^2$. Put $G=(\prod_v(|\Phi_v(t)|^2-N^2))^{k-1}>0$. Assume the Gram matrix $R_0$ of the archimedean correlation tensors after scaling by $\rho_p$ is independent of $i$ and $\rho_p\kappa_o(p,1)=r\sqrt G$. [Lean source · Squared amplitudes, common Gram matrix, and head density](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=170#L150)

Put $C=K_T(g)$ and $Q_C=|C\backslash Z|$. Let $\bar H$ and $\bar{\mathcal S}$ be the finite reduction images of the middle unitary group and Bessel subgroup. If $u_0$ is the order of the reduction of $\mathcal U$, the unipotent mass is $v=u_0^{-1}$ and $|\bar{\mathcal S}|=|\bar H|u_0$. The normalization gives $\mu_{\mathcal H}(C)=|\bar H|^{-1}$, and counting right cosets gives $M(Z)\le Q_C M(C)$. Taking $D=|\bar{\mathcal S}|u_0$ gives

$$
\rho(Z)\le D\,\mu_{\mathcal H}(C)\,Q_C\,M(C)^2,
\qquad \mathrm{packetConst}=D|\mathcal C|c_*.
$$

[Proof · Integrality and finite reduction orders control Haar volumes](/proof/notes?file=src%2FNew%2FFilling%2FGlobalToLocal.lean) · [Lean source · Express the mass ratio by the coset count and packet constant](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=182#L171)

For each $i$ put $x_i=(\gamma_i z)_{X_0}$ and group by $(c_i,x_i)$. The orbit point of the inverse relative position $\ell_i=(h_{c_i}^{-1}(\gamma_i)_{\mathrm{fin}}h_{c_i'})_T^{-1}$ is the tail vector of that group. It satisfies $x_i^*x_i=(t\bar t-N^2)/N$. The relative position is integral outside $T$, and integrality of the lattice basis changes makes $c_i.\mathrm{out}^{-1}x_i$ integral outside $T$. [Proof · Top-level relative position and tail vectors](/proof/notes?file=src%2FNew%2FFilling%2FGlobalToLocal.lean#l159-termposition_floorgroup_spec) · [Lean source · Group by class and rational tail coordinate](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=189#L183)

For each $i$ and each coordinate $a$ of $C\backslash Z$, there is a unique coordinate $b$ with $n_{i,T}^{-1}ab^{-1}\in C$ with $a,b$ evaluated at the chosen representatives. Use $(a,b)$ as the top-level correlation coordinate. If two labels in a group have the same coordinate and $\ell_i\ell_{i'}^{-1}\in C$, then $\gamma_i^{-1}\gamma_{i'}$ fixes $z$ and the original hyperbolic pairs and belongs to $\mathcal H$. Local principal congruence and integrality outside $T$ give the global level condition. Freeness at the column level gives $c_i'=c_{i'}'$ and puts the difference in $\mathcal U$, so the difference is the identity. The common $(a,b)$ also gives $\bar n_i=\bar n_{i'}$. Injectivity of the original tuples then gives $i=i'$. Thus the labels in each group inject as required for the local energy lower bound. [Lean source · Prove joint injectivity of the tail, class, and reduction labels](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=223#L200)

At each coordinate express the quadratic form of $R_0$ as a squared Gram norm. The local unfolding identifies $\mathcal J(p,\ell_i)_{a,b}$ times the archimedean correlation tensor with $\kappa_o(p,1)M(C)A_i(p)$. Multiplying by $\rho_p$, summing over $p$, and squaring gives contribution $G M(C)^2Y_i$ per coordinate. Apply the packet energy lower bound to all labels of one group. The energy on the nearby orbit is at least

$$
\mu_{\mathcal H}(C)Q_C M(C)^2G\sum_{i:(c_i,x_i)=z}Y_i
\ \ge\ \frac{\rho(Z)}D G\sum_{i:(c_i,x_i)=z}Y_i .
$$

[Proof · Unfold finite correlation tensors into the global amplitudes](/proof/notes?file=src%2FNew%2FFilling%2FGlobalToLocal.lean#l302-isfillinglevelcorrelation_smul_eq_cosetamplitude) · [Proof · Local lower bound for the packet energy](/proof/notes?file=src%2FNew%2FFilling%2FTopFloor.lean#l474-integralplaceisstdleveleventually_sum_packets_le_energy) · [Lean source · Combine the squared Gram norm with the mass ratio](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=211#L200)

Apply the one-sided Siegel estimate to bound the sum of the group lower bounds times $\operatorname{vol}(L)$ by $(1+b^{-6})|\mathcal C|c_*G$ times the local energy integral. The Gram matrix is positive semidefinite and all terminal parameters agree, so the integral is bounded by the nonnegative kernel combination $\Re\sum_{p,q}(R_0)_{pq}K_{\rm top}(p,q)$. Cancel the common positive factors $G,\rho(Z),\operatorname{vol}(L)$ to obtain the squared amplitude bound with factor $(1+b^{-6})\mathrm{packetConst}/(\rho(Z)\operatorname{vol}(L))$. [Proof · Bound the energy integral with a positive semidefinite kernel combination](/proof/notes?file=src%2FNew%2FFilling%2FTopFloor.lean#l561-integralplaceisstdlevellintegral_energy_le_topkernel) · [Lean source · Apply the Siegel bound and cancel the common factors](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=199#L185)

[Lean source](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=223#L156)

## Assemble the finite-place levels into a sieve system

### L235 Filling.IsFillingLevel.exists_finite_sieveSystem

Let $S_g$ specify the places at which the frame vectors must be fixed, and use the corresponding intermediate subgroup $Z$. For $j\le o$, let $J_j(p,q)$ be $\mathrm{floorForm}(j,p,q;1)$ divided by $\rho(Z)$. At $j=o+1$, use the top kernel divided by $\operatorname{vol}(L)\rho(Z)$ for a compact open additive subgroup $L$. The subgroup $Z$ contains the required local residual matrices. Joint continuity of the top kernel gives continuity of $J_{o+1}$. With a common last parameter the kernel is Hermitian on the common integration region. Applying its positivity statement to rank-one positive semidefinite test matrices gives positive semidefiniteness of the kernel matrix. [Proof · The frame-fixing intermediate subgroup and its volume saving](/proof/notes?file=src%2FNew%2FFilling%2FFixedLines.lean#l86-fillingisfillinglevelexists_intermediategroup_lines) · [Lean source · Normalize the levels and verify positivity and continuity](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=261#L235)

For $j<o$, the level integral identity expresses the Fourier integral of $J_{j+1}$ in its common $j$th coordinate as the weighted form at level $j$, with weight the additive character of the diagonal pairing. The finite majorant gives absolute integrability. At frequency zero the weight is one and the integral is $J_j$. For $j=o$ the last parameter $c$ only enters the top kernel's integration region, and the correlation tensor depends only on the preceding $o$ parameters. Set $t(\ell)=h(z,\ell^{-1}z)$ and use the variable $a=t(\ell)-c\in L$ for the condition $t(\ell)-c\in L$. Absolute integrability permits interchange of integrals. The top Fourier integral is the corresponding weighted form of level $o$ divided by $\rho(Z)$, times $\operatorname{vol}(L)^{-1}\int_L \psi(-\xi a)\,da$. The mean has modulus at most one and is one at $\xi=0$. [Integral identity at a nonterminal level](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l310-gaugeintegral_floorform_succ) · [Proof · Expand the weighted top-level correlation](/proof/notes?file=src%2FNew%2FFilling%2FTopFloor.lean#l513-integralplaceisstdlevelfloorform_top_eq_integral) · [Lean source · Change the common last parameter and keep the character mean](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=280#L262)

At a nonzero unit frequency use the bound for the weighted form at level $j$. For unequal head parameters use it with frequency $\xi=g^{-1}(p_i^{-1}-q_i^{-1})$. In both cases take exponent $k-n^7$ for the form and $n^6$ for the head weight. The rank bounds give $10^{10}n^4\le n^6\le n^7\le k$. From $\mathrm{md}(g)=g^{-2f}$ and $g\le b^{23}$ one gets

$$
(2/\mathrm{md}(g))^{n^6}
\le b^{(46f+1)n^6}\le b^{fn^9}.
$$

Cancel the normalizing factor $\rho(Z)$, leaving $\sqrt{[\xi]}^{\,k-n^7}\operatorname{denomIndex}(\xi)^{-6}b^{fn^9}$ times the two head weights. This gives the frequency and off-diagonal bounds of the sieve system. [Proof · Frequency bound with head weights](/proof/notes?file=src%2FNew%2FFilling%2FTopFloor.lean#l349-integralplaceisstdlevelenorm_floorform_le) · [Lean source · Compare the modulus power with powers of $b$](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=264#L243)

The level-zero form has modulus at most $Q(Z)/v^2$ because its two upper pairings combine into the squared modulus of one pairing. Dividing by $\rho(Z)$ gives $Q(Z)/(M(Z)M(C))$. The fixed-vector bound gives $b^{-6k|S_g|}Q(K)/(M(K)M(C))$. Apply the level-zero main-term bound for $K$ with exponent zero. Using $M(K)\le1+2^{-n}$ and integral nonunit volume at most one gives $Q(K)/(M(K)M(C))\le1+2^{-o}\le1+b^{-6}$. This verifies the sieve's initial bound. [Proof · Main-term bound for the level-zero phase integral](/proof/notes?file=src%2FNew%2FFilling%2FTopFloor.lean#l387-integralplaceisstdlevelfloorzeroform_le_main_term) · [Lean source · Initial bound and the factor from fixed vectors](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=293#L281)

[Lean source](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=293#L235)
