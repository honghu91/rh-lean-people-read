# Weights and local values of the splitting character on the norm-one torus

Suppose $E$ is equipped with Weil data. Write $\upsilon$ for the splitting Hecke character and $\upsilon_{U(1)}$ for its restriction to the norm-one group. Base change of an automorphic character $\mu$ is defined by $\operatorname{BC}(\mu)(x)=\mu(x/\bar x)$. [Definition of the restriction of the splitting character](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l278-weildataupsilonu1) · [Proof · Construction of base change](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterDefs.lean#l50-autcharbasechange)

## Base change on a local idele

### L16 AutChar.HasWeight.of_weight_eq

If the weight data for $\mu$ are $(e,\psi)$ and $e=e'$, replace each exponent $e_v$ in the definition by the equal exponent $e'_v$. This gives the weight data $(e',\psi)$, with the same support condition for the tame part. [Lean source · Substitute the equality of weight functions](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean&view=source&end=17#L16)

### L21 AutChar.HasWeight.exists_baseChange_finPart_locIdele

Let $\mu$ have tame part $\psi$ with $\psi_{\bar w}=1$. Let $y$ be the idele with component $x\in E_w^\times$ at $w$, and every other finite and infinite component equal to $1$. If $w\ne\bar w$, assume that $x$ is a local unit. Then $u=y/\bar y$ has integral unit components at $w$ and $\bar w$. If $w=\bar w$, conjugation preserves the valuation on $E_w$, so $x/\bar x$ is an integral unit. In both cases the finite part of $u$ is integral and the evaluation formula using the weight and tame parts applies. [Lean source · Compute the valuations at each place and check integrality](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean&view=source&end=29#L19)

All infinite components of $u$ are $1$. Outside $\{w,\bar w\}$ the finite components are also $1$, and $\psi_{\bar w}=1$. Thus the tame product reduces to $\psi_w(u_w\bmod w)$. The finite part of the base change on $y$ equals that residue-field evaluation. [Lean source · The support and triviality at the conjugate place leave only the $w$ factor](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean&view=source&end=29#L24)

### L34 AutChar.HasWeight.baseChange_finPart_locIdele

Assume further that $w\ne\bar w$ and $x\in\mathcal O_w^\times$. Then $\bar y$ has component $1$ at $w$, so $u_w=y_w/\bar y_w=x$. The preceding result gives the value $\psi_w(x\bmod w)$ for base change at the local unit. [Lean source · At the split place the $w$ component of the quotient is $x$](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean&view=source&end=37#L31)

## Constant weights, powers, and rank twists

### L43 WeilData.upsilonU1_hasWeight

If a norm-one idele $u$ has integral finite part, its finite inverse is also integral because it equals the conjugate. Thus its finite part is an integral unit. At such an idele the splitting character is the product of the infinite phases $\prod_v u_v/|u_v|$. Every $|u_v|=1$, so this becomes $\prod_v u_v$, the formula with constant weight $1$ and trivial tame part. [The phase condition on the splitting character](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean#l22-splittingchar) · [Lean source · Restrict the phase formula to norm-one ideles](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean&view=source&end=44#L43)

### L46 WeilData.hasWeight_upsilonU1_zpow

Apply the formula for integer powers of a character with specified weight. The weight of $\upsilon_{U(1)}^z$ is constant $z$. Integer powers of the trivial tame part remain trivial. [Proof · The general weight formula for integer powers](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean#l61-autcharhasweightzpow) · [Lean source · Multiply the constant weight $1$ by $z$](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean&view=source&end=47#L46)

### L49 WeilData.hasWeight_upsilonU1_pow

Taking the natural power $n$ agrees with taking the corresponding integer power, so $\upsilon_{U(1)}^n$ has constant weight $n$ and trivial tame part. [Lean source · Use the integer-power formula](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean&view=source&end=50#L49)

### L52 AutChar.HasWeight.mul_upsilonU1_pow

If the weight data for $\mu$ are $(e,\psi)$, multiplying by $\upsilon_{U(1)}^n$ adds $n$ to the weight at every infinite place and multiplies the tame part by the trivial character. The new data are $(n+e,\psi)$. [Proof · Multiplication of weight data](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean#l54-autcharhasweightmul) · [Lean source · Apply the multiplication formula](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean&view=source&end=53#L52)

### L57 AutChar.HasWeight.hasWeight_rankTwist

Let the index set have $n$ elements. The rank twist multiplies $\mu$ by $\upsilon_{U(1)}^{\lfloor n/2\rfloor}$. The weight becomes $e+\lfloor n/2\rfloor$, and the tame part remains $\psi$. [Definition of the rank twist](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l287-ranktwist) · [Lean source · Substitute the exponent $\lfloor n/2\rfloor$](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean&view=source&end=58#L55)

### L62 WeilData.baseChange_upsilonU1

Since $\upsilon(\bar x)=\upsilon(x)^{-1}$, for every full idele $x$ we have

$$
\operatorname{BC}(\upsilon_{U(1)})(x)
=\upsilon(x/\bar x)
=\upsilon(x)\upsilon(\bar x)^{-1}
=\upsilon(x)^2 .
$$

Thus base change gives the Hecke character $\upsilon^2$. [Lean source · Apply the conjugation identity for the splitting character to every $x$](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean&view=source&end=63#L60)

## The normalized finite character and the $p$-adic absolute value

### L70 WeilData.exists_chiFin_pow_eq_prod

Write $\chi_{\mathbb A}(y)=\upsilon(y)|y|_{\mathbb A}^{-1/2}$ and let $\chi_f$ be its restriction to finite ideles. Let $n=h_E>0$ be the class number of $E$. For a finite idele $x$, the fractional ideal of $x^n$ is principal. Choose $y\in E^\times$ so that the valuations of $x^n$ agree everywhere with those of the finite principal idele $y_f$. Since $\chi_f$ depends only on those valuations, $\chi_f(x)^n=\chi_f(y_f)$. [Lemma · The class-number power is principal up to local units](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean#l53-pow_classnumber_mem_principal_sup "Starts at the first subsection for these definitions or lemmas") · [Proof · The finite character depends only on valuations](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean#l78-chifin_congr) · [Lean source · Choose a principal idele with matching valuations](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean&view=source&end=73#L67)

The principal full idele $y$ satisfies $\upsilon(y)=1$ and $|y|_{\mathbb A}=1$, the second by the product formula. Hence $\chi_{\mathbb A}(y)=1$. At infinity, $\upsilon$ contributes $\prod_v\Phi_v(y)/|\Phi_v(y)|$, and the adelic absolute value raised to the power $-1/2$ contributes $\prod_v|\Phi_v(y)|^{-1}$. The product is $\prod_v\Phi_v(\bar y)^{-1}$. Factor the principal full idele into its finite and infinite parts to obtain

$$
\chi_f(x)^n=\chi_f(y_f)=\prod_v\Phi_v(\bar y) .
$$

[Proof · The splitting character's phases and finite part](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FUpsilonValues.lean#l91-upsilon_eq_prod_mul_of_v_eq) · [Lean source · The product formula and normalization of the infinite phases](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean&view=source&end=77#L70)

### L79 WeilData.norm_map_chiFin

Given $\iota:\mathbb C\hookrightarrow\mathbb C_p$, put $\rho_v(y)=\iota(\Phi_v(\bar y))$. Let $\widetilde\rho_v$ be projection of the finite adeles to the corresponding completion followed by extension of this embedding. Take $n,y$ from the preceding result. The valuations of $x^n$ and $y_f$ agree at all finite places, so their images under the extension have equal absolute values. Thus

$$
|\rho_v(y)|=|\widetilde\rho_v(x^n)|=|\widetilde\rho_v(x)|^n .
$$

Apply $\iota$ to the preceding formula for $\chi_f(x)^n$ and take absolute values. This gives $|\iota(\chi_f(x))|^n=(\prod_v|\widetilde\rho_v(x)|)^n$. Both bases are positive and $n>0$, so taking roots gives $|\iota(\chi_f(x))|=\prod_v|\widetilde\rho_v(x)|$. [The conjugated weight embedding](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FUnramifiedCharacters.lean#l109-weightembedding) · [Compare finite-adele valuations using absolute values after local extension](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FUnramifiedCharacters.lean#l87-norm_adeleextension_eq_iff) · [Lean source · Compare the $n$th powers and take roots](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean&view=source&end=82#L79)
