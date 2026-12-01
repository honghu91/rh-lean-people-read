# The level prime, local characters, and indices for the lift spaces

Fix admissible data. Write $X=\log x$, $W=\log x_1$, $B=\log b$, $M=M_\omega$, and $g=g_0g_1$. The field $E$ has $f$ infinite places, forming the set $\Phi$. The auxiliary primes $g_0,g_1$ determine the support of the local characters. The logarithm of the level prime $N$ is chosen using the nominal weights to cancel the main contribution to the row height. [Scales and prime conditions for the data](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l22-data) · [Proof · Uniform bounds for the scales](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean)

Rounding at each place and adding the gap between successive lifts account for the difference between the nominal weights and the integral weights of the lifts. [Proof · The additive weight bound and the error after taking logarithms](/proof/notes?file=src%2FNew%2FData%2FWeights.lean#l51-datalog_w_le)

To construct a global character from residue-field characters, check compatibility on integral elements of norm one. [Proof · Compatibility is sufficient for extension](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean#l82-autcharexists_hasweight_of_prod_eq_one)

## The different and the root discriminant

### L19 Data.hasLogBound_varpi

Write $A=3^{\lfloor\log_3 s\rfloor+5}2^s$, so $N_1=AN_0$. The prime divisors of $A$ already divide $N_0$, and the cyclotomic identity gives $\Phi_{N_1}(Z)=\Phi_{N_0}(Z^A)$. For an infinite place $v$, let $\xi=\Phi_v(\zeta)$. Then $\xi$ is a primitive $N_1$th root of unity and $\xi^A$ is a primitive $N_0$th root. By the chain rule and $|\xi|=1$, we have

$$
v(\varpi)=\sqrt d\,|\Phi_{N_1}'(\xi)|
=\sqrt d\,A\,|\Phi_{N_0}'(\xi^A)|.
$$

The first equality relates the generators of the absolute and relative differents. The derivative of a cyclotomic polynomial is nonzero at its roots, which are simple. The definition of $C=P.c$ gives $|\log|\Phi_{N_0}'(\xi^A)||\le C$ and $\frac12\log d\le C$. The tower multiplier satisfies $11X\le\log A\le11X+\frac15\log B$. Using $100\log B\le X$ and $10^{12}C\le\log B$ to bound the remaining terms gives $10X\le\log v(\varpi)\le12X$. [Proof · Compare the absolute values of the different generators](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l364-parametersinfiniteplace_apply_varpi) · [Proof · Bounds for the tower multiplier](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l151-位点倍率的界) · [Lean source · Substitute into the cyclotomic polynomial and bound its derivative](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=27#L19)

### L30 Data.hasLogBound_rootDisc

Put $\Delta=\operatorname{rd}(E)$. The norm formula for the different gives $\Delta^f=\prod_{v\in\Phi}v(\varpi)$. Each factor is between $x^{10}$ and $x^{12}$ by the previous result, so $x^{10f}\le\Delta^f\le x^{12f}$. As $f>0$, taking the positive real $f$th root gives $x^{10}\le\Delta\le x^{12}$. [Proof · Norm identity for the different generator](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l358-parametersprod_varpi_eq_rootdiscr_pow) · [Lean source · Transfer the bounds at individual places to the root discriminant](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=33#L29)

## Residue fields and local characters

### L37 Data.piGBar

Embed $\pi_G\in\mathcal O_K$ in $\mathcal O_E$ and take its CM conjugate. Denote the resulting integer by $\bar\pi_G$. Its prime divisors determine the local levels at the auxiliary primes. [Lean source · Inclusion of rings of integers and conjugation](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=37#L35)

### L41 Data.IsChosen

A finite place $w$ is chosen precisely when its prime ideal contains $\bar\pi_G$, that is, when the place divides this integer. [Lean source · Define the chosen places by ideal membership](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=41#L39)

### L45 Data.ChosenPlace

For $i\in\{0,1\}$, retain the chosen places whose prime ideals contain $g_i$. They form the type of chosen places above the $i$th auxiliary prime. [Lean source · Impose divisibility of both $\bar\pi_G$ and $g_i$](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=45#L43)

### L47 Data.piGBar_mul_star

Map $\pi_G\overline{\pi_G}=g_0g_1$ from $\mathcal O_K$ to $\mathcal O_E$. The embedding commutes with CM conjugation. The integer defining the chosen places is the image $p_G=\overline{\pi_G}$ in $\mathcal O_E$, so $p_G\overline{p_G}=g$. [Lean source · The chosen places and the norm identity](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=48#L35)

### L50 Data.piG_ne_zero

Both $g_0,g_1$ are positive primes. If $\pi_G=0$, the left side of $\pi_G\overline{\pi_G}=g_0g_1$ is zero and the right side is positive. Hence $\pi_G\ne0$. [Lean source · Use nonvanishing of the norm](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source#L50)

### L52 Data.piGBar_ne_zero

Conjugation is an automorphism, and the inclusion $\mathcal O_K\hookrightarrow\mathcal O_E$ is injective. Both preserve nonzero elements, so $p_G\ne0$. [Lean source · The embedding and conjugation preserve nonvanishing](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source#L52)

### L54 Data.exists_cofactor

Given $i\in\{0,1\}$, set $c=g_{1-i}$. Substituting in $p_G\overline{p_G}=g_0g_1$ gives $p_G\overline{p_G}=g_ic$. The auxiliary primes are distinct, so $\gcd(g_i,c)=1$. [Lean source · Take the other prime as cofactor](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=55#L54)

### L57 Data.isChosen_iff

If the prime ideal of the finite place $w$ contains $p_G$, it contains $p_G\overline{p_G}=g_0g_1$. Primality then implies that it contains some $g_i$. Conversely, containment of both $p_G$ and some $g_i$ implies $p_G\in w$, the condition defining a chosen place. [Lean source · Use primality to separate a product](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=58#L57)

### L62 Data.q_eq_g

Suppose $w\mid g_i$. The data give $g_i\equiv1\bmod N_1d$, so the cyclotomic and quadratic components of Frobenius are both $1$. The residue degree is the order of Frobenius, hence equals $1$, and $q_w=|\kappa(w)|=g_i$. [Proof · The Frobenius order determines the residue field size](/proof/notes?file=src%2FNew%2FData%2FWeilDataOfE.lean#l158-parametersq_eq_of_modeq_one) · [Lean source · Apply the result to $g_i$](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=63#L60)

### L65 Data.finite_isChosen

The chosen places are the nonzero prime ideals containing the nonzero principal ideal $(p_G)$. In a Dedekind domain, each nonzero ideal has only finitely many prime ideal factors. Hence there are finitely many chosen places. [Lean source · Identify the chosen places with prime factors of a principal ideal](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=66#L65)

### L70 Data.exists_residue_char_of_order

For a chosen place $w$, take $i$ with $w\mid g_i$. The group $\kappa(w)^\times$ is cyclic of order $g_i-1$, and $M^2\mid g_i-1$. Send a generator to a primitive complex $M^2$th root of unity. This gives a character $T_w$ of the multiplicative group of order $M^2$. Extending it by zero at zero yields the residue-field multiplicative character used in Lean. [Lean source · Construct the character using the residue field size and divisibility](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=72#L68)

### L76 Data.ω

At each chosen place, choose the character $T_w$ from the preceding result and set $\omega_w=T_w^M$. At every other place, use the trivial character. [Lean source · Choose a character of order $M^2$ and raise it to the $M$th power](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=76#L74)

### L79 Data.orderOf_ω

At a chosen place $\operatorname{ord}(T_w)=M^2$. The order formula for powers gives

$$
\operatorname{ord}(\omega_w)=\operatorname{ord}(T_w^M)
=\frac{M^2}{\gcd(M^2,M)}=M.
$$

[Lean source · Use the formula for the order to get exactly $M$](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=80#L78)

### L82 Data.omega_eq_one_of_not_isChosen

If $w$ is outside the set of chosen places, the definition of $\omega$ gives $\omega_w=1$. [Lean source · Substitute the trivial branch](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source#L82)

### L84 Data.omega_zpow_mul_pow_eq_one

Suppose $\psi_w=1$ and $n\in\mathbb Z$. At a chosen place $w$, the character $\omega_w$ has order $M$, so $(\omega_w^n\psi_w)^M=(\omega_w^M)^n=1$. At all other places $\omega_w=1$, giving the same equality. [Lean source · Treat the chosen places and the trivial characters](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=85#L84)

## Automorphic characters of the norm-one torus from local data

### L89 Data.exists_char_hasWeight

Fix natural numbers $a,n$. We seek an automorphic character of weight $v\mapsto-a w_0(v)$ and tame part $\omega^n$. The tame part is supported on the finite set of chosen places. The extension lemma also requires that for every $u\in\mathcal O_E$ with $u\bar u=1$, the product of the infinite and finite tame evaluations equals $1$. [Lemma · Compatibility on integral elements of norm one](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean#l82-autcharexists_hasweight_of_prod_eq_one)

Such a $u$ is a root of unity because its absolute value is $1$ under every complex embedding. Thus $u=\zeta^k$, in particular $u^{N_1}=1$. At a chosen place, $\omega_w$ is the $M$th power of another character. Since $N_1\mid M$, we have $\omega_w(u\bmod w)=T_w((u\bmod w)^M)=1$. The product of the finite tame evaluations therefore equals $1$. [Lemma · Integral elements of norm one are roots of unity](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean#l28-pow_torsionorder_eq_one) · [Proof · Every root of unity is a power of $\zeta$](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l239-parametersexists_zeta_pow_eq) · [Proof · Divisibility of the moduli](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l71-parametersn₁_mul_d_dvd_m_omega)

The weight $w_0(v)$ has the form $b_i+h_2$, with both possible $b_i$ multiples of $N_1$. Since $\Phi_v(u)^{N_1}=1$, the infinite part becomes

$$
\prod_{v\in\Phi}\Phi_v(u)^{-a w_0(v)}
=\left(\prod_{v\in\Phi}\Phi_v(u)\right)^{-a h_2}
=\operatorname{Nm}_{E/K}(u)^{-a h_2},
$$

Take the image of the relative norm under $K\hookrightarrow\mathbb C$. The minimal polynomial of $\zeta$ over $K$ is $\Phi_{N_1}$. As $N_1>2$, this cyclotomic polynomial has even degree and constant term $1$. Thus $\operatorname{Nm}_{E/K}(\zeta)=1$ and therefore $\operatorname{Nm}_{E/K}(u)=1$. The two evaluations together satisfy the compatibility condition, so the desired character exists. [Definitions of the weights and the rounding operation](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l88-dataroundup "Starts at the first subsection for these definitions or lemmas") · [Proof · The CM-type product equals the relative norm](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l249-parametersprod_phi_eq_norm) · [Lean source · Verify the finite and infinite parts and extend](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=97#L87)

### L101 Data.muFlat

Apply the automorphic character existence lemma at $(a,n)=(1,0)$ and choose a character $\mu^\flat$ of the norm-one torus with weight $-w_0$ and trivial tame part. [Lean source · Choose a fixed character using existence](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=101#L99)

### L105 Data.χ

At $(a,n)=(0,1)$, choose an automorphic character $\chi$ with weight zero and tame part $\omega$. [Lean source · Choose a character with the prescribed tame part](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=105#L103)

### L108 Data.muFlat_hasWeight

The compatibility theorem with $(a,n)=(1,0)$ gives an automorphic character of weight $-w_0$ and tame part $\omega^0=1$. The chosen character is $\mu^\flat$. [Lean source · Extract the weight and tame part of $\mu^\flat$](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=108#L99)

### L111 Data.chi_hasWeight

At $(a,n)=(0,1)$ the theorem gives weight $0$ and tame part $\omega^1=\omega$. The chosen character with these properties is $\chi$. [Lean source · Extract the weight and tame part of $\chi$](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=111#L103)

### L115 Data.Pair

A pair consists of an integer $1\le z\le t$, an automorphic character $\nu$, and its infinite weight $-c(v)$, together with its tame part. Each $c(v)$ lies between $z$ and $4b$. The tame part is trivial at every place outside the chosen set. [Lean source · The weight, bounds, and tame support for a pair](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=122#L113)

### L126 Data.rowParameter

Number the entries from $i=0$. For $i<k-1$, entry $i$ is $\lfloor k/2\rfloor-1-i$. The other entries are $h_2-w_{i+2-k}(v)$, the negative of the weight for that stage after subtracting half the gap. [Lean source · Split the entries of the row parameter into two ranges](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=126#L124)

## Choosing the level prime

### L128 Bounds for the period constant

Put $c_K=\mathrm{chowlaSelbergConst}(d)$. Since $\Omega=e^{c_K}(2\pi/\Delta)$, we have

$$
\log\Omega=c_K+\log(2\pi)-\log\Delta .
$$

Use $|c_K|\le C$, $10X\le\log\Delta\le12X$, and $0\le\log(2\pi)\le\log 8$. Then $-C-12X\le\log\Omega\le C+\log8-10X$. The scale conditions give $C\le X$ and $C+\log8\le10X$, yielding $e^{-13X}\le\Omega\le1$. [Definition of the period constant](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l87-parametersbigomega) · [Lean source · Use the bounds on $C$ and the root discriminant](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=129#L128)

### L133 Data.logLevelTarget

The target logarithm for the level prime is
$\lambda=m f^{-1}\sum_{v\in\Phi}\log w_{\rm nom}(v)+(m-1)\log(g\,\operatorname{rd}(E)/(2\pi))-\frac{15}{2}\log b$.
The first term uses the mean logarithm of the nominal weight over the infinite places. The second term uses the product of the auxiliary primes and the root discriminant. The last term lowers the target. [Lean source · Define the logarithmic target using weights, norms, and the scale](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=134#L131)

### L137 Data.logLevelTarget_mem_Icc

Put $G_0=\log(g\Delta/(2\pi))$ and $\bar w=f^{-1}\sum_{v\in\Phi}\log w(v)$, where $w$ is the nominal weight used in the prime sum. From $e^{20B}\le g\le e^{22B}$, $10X\le\log\Delta\le12X$, and $B\ge10^{12}X$, we obtain $2B\le G_0\le27B$. The nominal weight is $a/x$ or $a/x_1$. Use $xb\le a\le xb+N_1$, $N_1\le xb$, $x_1\ge x$, and $B\ge10^6 W$ to obtain $1\le w(v)\le 2b\le b^2$. Thus $0\le\bar w\le2B$. [Proof · Bound the product of the auxiliary primes](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l165-辅助素数乘积的界) · [Formula and bounds for the nominal weight](/proof/notes?file=src%2FNew%2FData%2FWeights.lean#l14-datanominalweight_mem_icc "Starts at the first subsection for these definitions or lemmas")

Insert these two intervals into the target

$$
\lambda=m\bar w+(m-1)G_0-\tfrac{15}{2}B.
$$

The lower bound is $(2m-\frac{19}{2})B\ge mB$, since $m\ge10000$. The upper bound is $2mB+27(m-1)B-\frac{15}{2}B\le29mB$. [Lean source · Target formula and interval estimate](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=141#L131)

### L145 Data.N

Admissibility gives, for each $U\in[100B,2^s]$, a prime $N\equiv1\bmod M^2$ whose logarithm belongs to $[U,U+\sqrt B]$. Take $U=\lambda$. The lower endpoint satisfies $100B\le mB\le\lambda$. For the upper endpoint, $2^s=m^{22}$, and $B\le e^{X/100}$ and $m\ge e^{X/2}$ imply $29B\le m^{21}$. Hence $\lambda\le29mB\le2^s$. This proves that the prime can be chosen as stated. [Proof · Express the power of two in terms of $m$](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l148-二次幂与-m-的关系) · [Proof · A prime in a prescribed congruence class in the short window](/proof/notes?file=src%2FLib%2FAnalytic%2FPrimes%2FAuxiliaryPrimes.lean#l69-exists_prime_modeq_one_log_mem) · [Lean source · Put $\lambda$ in the allowed range and choose $N$](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=146#L143)

### L149 Data.N_prime

Primality is the first property of the witness used to choose $N$. Thus $N$ is prime. [Lean source · Extract primality from the choice](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=149#L143)

### L151 Data.N_modEq_one

The choice of $N$ ensures $M^2\mid N-1$, and $N_1d\mid M$. Hence $N_1d\mid N-1$, or $N\equiv1\bmod N_1d$. [Proof · The conductor divides $M$](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l71-parametersn₁_mul_d_dvd_m_omega) · [Lean source · Reduce the congruence to the conductor](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=152#L151)

### L157 Data.log_N_mem_window

The last property in the choice of $N$ gives $\lambda\le\log N\le\lambda+\sqrt B$. The row height cancellation of $mA(\bar w+G_0)$ uses the lower bound. [Lean source · Extract the bounds for the short window](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=158#L154) · [Proof · How the level cancels the main term in the row height](/proof/grh#行高与层素数的选取)

### L161 Data.log_N_mem_Icc

The inequality $\log N\ge\lambda$ gives $\log N\ge mB$. Also $B\ge1$ and $m\ge1$ imply $\sqrt B\le mB$, so $\log N\le29mB+\sqrt B\le30mB$. [Lean source · Bound the short window by a uniform interval](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=162#L160)

### L164 Exponential bounds for the logarithm of the level prime

Combine $mB\le\log N\le30mB$ with $e^{X/2}\le m\le2e^{X/2}$ to obtain

$$
e^{X/2+\log B}\le\log N\le60e^{X/2+\log B}\le e^{X/2+\log B+32}.
$$

These are exponential bounds on $\log N$ itself. [Lean source · Express the interval as an exponential bound](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=165#L164)

### L167 The primality instance for the level prime

Register the established fact that $N$ is prime as an instance for use in later finite-field and splitting arguments. [Lean source · The primality instance](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source#L167)

### L169 An exponential lower bound for the level prime

Since $m\ge10000$ and $B>0$, we have $\log N\ge mB\ge101B$. Exponentiation gives $N\ge e^{101B}$. [Lean source · Exponentiate the lower bound for $\log N$ to bound $N$](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=170#L169)

### L173 Data.exists_pi_mul_star

As $4\mid N_1d$, we have $N\equiv1\bmod4$. Fermat's two-squares theorem gives natural numbers $a,b$ with $N=a^2+b^2$. The field $E$ contains a primitive $5040$th root of unity, so its ring of integers contains $\mathbf i$ satisfying $\mathbf i^2=-1$ and $\bar{\mathbf i}=-\mathbf i$. Take $\pi=a+b\mathbf i$. Then

$$
\pi\bar\pi=(a+b\mathbf i)(a-b\mathbf i)=a^2+b^2=N.
$$

[Mathlib source · Fermat's theorem on sums of two squares](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/SumTwoSquares.lean#L29-L35) · [Lemma · An integral $\mathbf i$](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l235-stablyunramexists_i_c%E2%82%80) · [Lean source · Construct $\pi$](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=175#L172)

### L178 Data.π

Choose $\pi\in\mathcal O_E$ with $\pi\bar\pi=N$ from the norm existence lemma. Its prime factors determine the split places for the column level. [Lean source · Choose an integer of relative norm $N$](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=178#L177)

### L182 Data.π_mul_star

Fix $\pi$ as above. The defining condition of the choice is $\pi\bar\pi=N$. [Lean source · Extract the norm identity of the chosen integer](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=182#L177)

## Characters of the lifts and basis index sets

### L186 Data.TameChar

Tame character data consist of an automorphic character of weight zero, a tame part $\psi_w$, and a finite set of places $Q$. Each $\psi_w$ outside $Q$ is trivial, $Q$ is disjoint from its conjugate, and the product of its place norms is coprime to $g_0g_1N$. [Lean source · Weight, tame support, conjugate disjointness, and coprimality](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=192#L184)

### L195 Data.TameChar.levelNorm

The level norm of the tame character is the product of the residue field sizes $q_w$ over the places in $Q$. For the empty set the product is $1$. [Lean source · Multiply the residue field sizes at the additional places](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=195#L194)

### L199 Data.Twist

A twist additionally requires that the tame component $\psi_w$ be nontrivial for each $w\in Q$. Hence $Q$ is the exact support of the nontrivial tame components. [Lean source · Require nontriviality at every place in the support](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=199#L197)

### L201 The trivial twist

Take the automorphic character $1$, the set $Q=\varnothing$, and the tame part constantly $1$. The weight is zero, and the tame part is trivial outside the set. The conditions inside the set and the disjointness from its conjugate hold for the empty set. The empty product of place norms is $1$ and is coprime to $gN$. This defines the distinguished element of the twist type. [Lean source · Tame character and twist conditions for the trivial example](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=201#L184)

### L203 The tame character underlying a twist

The twist condition adds nontriviality of the tame part at each place of $Q$. The underlying automorphic character and its support satisfy all conditions for a tame character. [Lean source · Take the underlying tame character](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=206#L197)

### L206 Data.TameChar.one

The distinguished trivial twist gives a tame character with trivial automorphic character, empty set of places, and tame part equal to the identity everywhere. [Lean source · Take the tame character of the trivial twist](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=206#L205)

### L210 Data.μ₀

Let $\upsilon$ be the restriction of the splitting character to the norm-one torus and let $h$ be the weight gap. With trivial twist, the character at stage $j$ is defined by $\mu_j^0=\mu^\flat(\upsilon^{-h}\chi)^j$. [Lean source · Form the base character using the gap and the prescribed characters](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=210#L208)

### L213 Data.mu₀_hasWeight

The restriction $\upsilon$ of the splitting character to $U(1)$ has constant weight $1$ and trivial tame part. Thus $\upsilon^{-h}\chi$ has weight $-h$ and tame part $\omega$. Raising it to the $j$th power and multiplying by $\mu^\flat$ gives

$$
\mu_j^0=\mu^\flat(\upsilon^{-h}\chi)^j,\qquad
\operatorname{wt}(\mu_j^0)(v)=-w_0(v)-jh=-w_j(v),
\qquad \operatorname{tame}(\mu_j^0)=\omega^j.
$$

Under multiplication, weights add and tame parts multiply. Use $w_j(v)=w_0(v)+jh$. [Lemma · Multiply characters with specified weights and tame parts](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean#l54-autcharhasweightmul) · [Lemma · Take integer powers of characters with specified weights and tame parts](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean#l61-autcharhasweightzpow) · [Lemma · The weight of the splitting character on $U(1)$](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean#l43-weildataupsilonu1_hasweight) · [Lean source · Compute the weight and tame part of $\mu_j^0$](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=215#L208)

### L218 Data.liftChar

For a tame character $\vartheta$, multiply the base character at stage $j$ by $\vartheta$, giving $\mu_j^0\vartheta$. [Lean source · Apply the common twist at this stage](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=218#L217)

### L222 Data.liftTamePart

At stage $j$, the tame component at each place is the product of $\omega_w^j$ and the twist's tame component $\psi_w$. [Lean source · Multiply the components place by place](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=222#L220)

### L224 Data.hasWeight_liftChar

The tame character $\vartheta$ has weight zero and tame part $\psi$. Thus the lift character $\mu_j^0\vartheta$ still has weight $-w_j$, and its tame part is $(\omega_w^j\psi_w)_w$. [Lean source · Apply the multiplication formula to the lift character](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=225#L217)

### L228 Data.LiftIndex

The lifts are indexed by natural numbers $1\le j\le m$, where $m$ is the number of lifts. [Lean source · Take the bounded interval of natural numbers](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=228#L227)

### L231 BlockIndex

For the initial index type $S$ and the added type $T$, set $B_0=S$ and append one disjoint block at each step, $B_{j+1}=B_j\sqcup T$. Thus the $j$th term represents the original block and $j$ separately indexed extra blocks. [Lean source · Append a block recursively by disjoint union](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=231#L230)

### L234 BlockIndex.firstBlock

The recursion is $B_0=S$ and $B_{j+1}=B_j\sqcup T$. At $j=0$, the inclusion of the first block is the identity of $S$. Given $S\hookrightarrow B_j$, compose it with the left inclusion $B_j\hookrightarrow B_j\sqcup T$ to obtain the next inclusion. [Lean source · Construct the inclusion recursively](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=235#L230)

### L239 BlockIndex.equivSum

Given a bijection $S\simeq\alpha$, we have $B_j\simeq\alpha\sqcup(\{0,\ldots,j-1\}\times T)$. In the case $j=0$ the second term is empty, and the given bijection suffices. At the successor step, the existing blocks have indices $0,\ldots,j-1$ and the added copy of $T$ can be indexed by $j$. The cardinality computation is

$$
|B_{j+1}|=|B_j|+|T|
=|\alpha|+j|T|+|T|
=|\alpha|+(j+1)|T|.
$$

Lean uses the cardinal identity for types, so the same calculation applies to arbitrary types $S,T$. Choose the successor bijection using equality of the cardinalities. [Lean source · Keep the given bijection at stage zero and use the cardinal identity at the successor step](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=241#L237)

### L245 instFintypeYT

When $S,T$ are finite types, $B_0=S$ is finite. If $B_j$ is finite, its disjoint union with $T$ is the finite type $B_{j+1}$. Recursing on $j$ gives a finite enumeration for each index type. [Lean source · Supply a finite index type at every stage by recursion](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=246#L245)

### L248 BlockIndex.card

Apply the block decomposition using the identity bijection on $S$. Cardinalities add under disjoint union and multiply under Cartesian products, giving $|B_j|=|S|+j|T|$. [Lean source · Count disjoint unions and products using the bijection](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=249#L248)

### L252 Data.ϱ

Put $\varrho=\lfloor m/2\rfloor-1$, using natural-number subtraction truncated at zero. This is the number of hyperbolic planes in the initial Bessel frame. [Lean source · Derive the number of hyperbolic planes from the number of lifts](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=252#L251)

### L255 Data.InitIndex

The initial indices of $X_j$ are $\mathrm{Fin}(n_j-1)$, with $n_j-1$ elements, leaving the final coordinate to be indexed separately. [Lean source · The finite type for the initial coordinates](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=255#L254)

### L259 Data.X

Take the disjoint union of the initial indices at stage $j$ with a singleton. Its new point labels the distinguished final basis vector. [Lean source · Add the final index](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=259#L257)

### L263 Data.shape

The initial Bessel shape records $\varrho$ hyperbolic planes, the indices of $X_0$, and the distinguished final coordinate of $X_0$. [Lean source · Assemble the initial Bessel shape](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=263#L261)

### L267 Data.RowIndex

Take the Bessel indices of the initial shape. They comprise the hyperbolic pairs $e_i,e_i^*$, the indices of $X_0$, and the middle vector $z$. [Lean source · Read the row indices from the initial shape](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=267#L265)

### L270 Data.Y

At stage $j$, the indices of $Y_j$ begin with the initial row indices, followed by $j$ blocks of $t$ elements each. [Lean source · Apply the block recursion to $Y_j$](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=270#L269)

### L274 Data.card_rowIndex

The row indices of $Y_0$ consist of $\varrho$ hyperbolic pairs, the $n_0=k$ indices of $X_0$, and one middle index. Their number is $2\varrho+k+1$. Since $m=2^{e+1}\ge2$, we have $2\varrho=2(m/2-1)=m-2$. Substitution gives $2\varrho+k+1=m+k-1=r$. [Indices of the hyperbolic part and middle block](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExtendColumns.lean#l51-shapebesselindex) · [Lean source · Count the row indices and substitute $k+m=r+1$](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=274#L251)

### L276 Bounds for the number of row indices

The preceding result gives $|\operatorname{RowIndex}|=r$. Substitute this equality in any upper or lower bound on $r$ to obtain the corresponding bound on the number of row indices. [Lean source · Transfer bounds to the number of row indices](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=277#L276)

### L281 Data.basisNumber

Since $|\operatorname{RowIndex}|=r$, choose a bijection with $\{0,\ldots,r-1\}$. This numbering assigns the coordinatewise archimedean parameters and signs to the row indices. [Lean source · Define the numbering and use it for the doubled parameter](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=285#L279)

### L285 Data.paramW

Send the row index $i$ to its chosen number and take twice the corresponding row parameter at $\tau$. The doubled integer parameter records the infinity type for $W_j$ and $Y_0$. [Lean source · Double the parameter at the chosen row number](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=285#L283)

### L289 Data.entrySign

For natural numbers $o,j,a$, the sign is $(-1)^{o+a+\min(a-o,j)}$, with $a-o$ truncated at zero. At $j=0$, the recursive clause flips the sign whenever $o$ increases by one, giving $(-1)^{o+a}$ in that case as well. [Lean source · The recursive and general formulas for the sign](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=289#L287)

### L291 Data.ite_odd_eq_sub_emod

A natural number $j$ has remainder $0$ or $1$ modulo $2$. With remainder $0$, both sides are $y$. With remainder $1$, both sides are $y-1$. Thus the parity cases give the single expression $y-(j\bmod 2)$. [Lean source · Check the two possible remainders](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source#L291)

### L295 Data.signsW

For $W_j$, use the positive sign at row numbers less than $\mathrm{posRank}(j)=k+j-1$, and the negative sign at the other row numbers. [Lean source · Use the positive rank as the threshold for the signs](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=295#L293)

### L299 Data.chosen

The input consists of the auxiliary prime index $i$ and a chosen place above that prime. The map takes the underlying finite place $w$. [Lean source · Project a labeled place to its underlying place](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=299#L297)

### L302 Data.G

At each chosen place $w$, take the general linear group over its residue field, indexed by $\operatorname{RowIndex}$. Their product is the finite group $\mathcal G$, whose matrices in each factor have rank $r$. [Lean source · Take the product over the chosen places at the two auxiliary primes](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=302#L301)

### L304 Finiteness of the chosen places above each auxiliary prime

Filter the finite set of chosen places by $w\mid g_i$. The subset is precisely $\operatorname{ChosenPlace}(i)$ and is finite. Thus the product $\prod_{i,w}\mathrm{GL}_r(\kappa(w))$ and its polynomial families can be indexed by these pairs. [Lean source · Use the finite subset to index the finite group](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=310#L297)

### L308 Data.goodTupleFamilies

For each $g_i$, use $\operatorname{goodTuples}$ to take the good families of monic polynomials of degree $r$ over the residue fields above that prime, with modulus parameter $M_\omega$. Take the product over both $i$ and combine the two indices into $(i,w)$. This gives the good label families for $\mathcal G$. [Conditions on good polynomial families](/proof/notes?file=src%2FNew%2FTrace%2FBadShare.lean#l55-goodtuples) · [Lean source · Take the labels for each auxiliary prime and reindex](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=310#L306)

### L314 Data.e₀

For each good label family $c$, take its label idempotent in the group algebra $\mathbb C[\mathcal G]$. Their sum is the operator $e_0$ used to select the space of good forms. [Tensor-product idempotent for a label family](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean#l108-tupleidem) · [Lean source · Sum over all good labels](/?file=src%2FNew%2FSeesaw%2FIndexTypes.lean&view=source&end=314#L312)
