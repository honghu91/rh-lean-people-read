# Frobenius spacing of thick places

### L12 fixes_emb_of_fixes_rootsOfUnity

Suppose $g\in G_\ell$ fixes every root of unity of order dividing $\mathrm{cycloConductor}$. Embed $E$ in the corresponding cyclotomic field over the rationals and extend $e:E\to\overline{\mathbb Q}_\ell$ to that field. Since $g$ fixes the image of the primitive root, the extension and its composition with $g$ agree on the generator of the cyclotomic field. They therefore agree on the field, and restriction to $E$ gives $g(e(x))=e(x)$. [Embedding of the parameter field into a cyclotomic field](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l104-parameterstocyclofield) · [Lean source · Compare extensions on the cyclotomic generator](/?file=src%2FNew%2FSelmer%2FThickSpacing.lean&view=source&end=16#L12)

### L18 cmSign_spec

If the complex embedding $\sigma$ is the representative chosen by the CM type, $\operatorname{cmSign}(\sigma)=1$, and the values of $\sqrt{-d}$ and the primitive root are the chosen values. The other embedding is its complex conjugate, which negates $\sqrt{-d}$ and inverts the root of unity. Thus in both cases $\sigma(\sqrt{-d})=\operatorname{cmSign}(\sigma)\sqrt{-d}$, and the chosen embedding takes $\zeta$ to $\sigma(\zeta)^{\operatorname{cmSign}(\sigma)}$. [Lean source · Compare an embedding with its complex conjugate](/?file=src%2FNew%2FSelmer%2FThickSpacing.lean&view=source&end=20#L18)

### L30 placeClass_ratio

Let $\sigma=\iota_\ell^{-1}g^{-1}e$ and $\sigma'=\iota_\ell^{-1}(g')^{-1}e$, and take the ratio of places $y$ satisfying $[\sigma']y=[\sigma]$. Suppose $g'g^{-1}$ sends $e(\zeta)^{\ell^a}$ to its $\ell^n$-th power. Use the chosen CM-type representatives to express the values of $\sigma,\sigma'$ at $\zeta$, with signs $\epsilon_\sigma,\epsilon_{\sigma'}$. The exponent of the Galois element corresponding to the place ratio on $\zeta$ is the place class. The assumed power relation shows that the primitive root's order $N_1$ divides the difference of exponents multiplied by $\ell^a$. For each $m\mid N_1$ with $(m,\ell)=1$, cancel $\ell^a$ in the congruence to obtain

$$
\operatorname{placeClass}_m(y)\equiv \epsilon_\sigma\epsilon_{\sigma'}\,\ell^n\pmod m .
$$

[Evaluation formulas for the CM sign](/proof/notes?file=src%2FNew%2FSelmer%2FThickSpacing.lean#l18-cmsign_spec) · [Evaluation formula for multiplication of places](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l183-parametersphi_mul) · [Lean source · The exponent congruence](/?file=src%2FNew%2FSelmer%2FThickSpacing.lean&view=source&end=39#L27)

### L45 not_thick_of_short_arc

Suppose $\ell\le kt$ and $0<i<n\le27s$, and that $g'g_1^{-1}$ and $g'g^{-1}$ send $e(\zeta)^{\ell^a}$ to its $\ell^i$-th and $\ell^n$-th powers, respectively. Suppose the places read from $g'$ and $g$ are thick. If the place read from $g_1$ is thick as well, take the ratios of the intermediate place and the other endpoint to the place read from $g'$. The squares of the corresponding place classes are $\ell^{2i}$ and $\ell^{2n}$, respectively, since squaring removes the CM signs. [Congruence for ratios of places](/proof/notes?file=src%2FNew%2FSelmer%2FThickSpacing.lean#l30-placeclass_ratio) · [Lean source · Square the place ratios](/?file=src%2FNew%2FSelmer%2FThickSpacing.lean&view=source&end=50#L43)

If $\ell=2$, work modulo $3^{\lfloor\log_3s\rfloor+5}$. The classes of thick places are all $-1$, so the square of the intermediate ratio is $1$, forcing $4^i=1$. But the order of $4=1+3$ is $3^{\lfloor\log_3s\rfloor+4}>27s\ge i$, a contradiction. If $\ell$ is an odd prime, work modulo $2^{s+1}$. The squared classes satisfy $(\ell^{2i})^n=(\ell^{2n})^i$, so the place-class ratios raised to powers $2n$ and $2i$, respectively, agree. The three-term condition forces the first ratio to be $1$, giving $\ell^{2i}\equiv1\pmod{2^{s+1}}$. The 2-adic valuation lemma gives $2^s\le(\ell+1)2i\le(kt+1)54s$. Yet the scale bounds give $(kt+1)54s<2^s$, since $2^s=m^{22}\ge e^{11X}$ while $s\le32X$, $k\le r\le3e^{5X}$, $t=5r$, and $X\ge100$. In both cases the intermediate place cannot be thick. [Power and scale comparison](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l148-%E4%BA%8C%E6%AC%A1%E5%B9%82%E4%B8%8E-m-%E7%9A%84%E5%85%B3%E7%B3%BB) · [Lean source · The contradictions for the two prime cases](/?file=src%2FNew%2FSelmer%2FThickSpacing.lean&view=source&end=57#L48) · [Three-term condition](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l22-data) · [2-adic valuation lemma](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean#l77-two_pow_dvd_or_of_pow_eq_one "Starts at the first subsection for these definitions or lemmas")

[Lean source](/?file=src%2FNew%2FSelmer%2FThickSpacing.lean&view=source&end=57#L45)

### L64 cmSign_eq_of_thick

Suppose $\ell\mid N_1d$ and the places read from $g,g'$ are thick. First suppose $\ell\mid N_1$. If the signs were opposite, the definition of the complex embeddings would make the local Galois element $gg'^{-1}$ send $x=e((1+\sqrt{-d})/2)$ to $1-x$. The local Galois action preserves the norm, so the two $\ell$-adic norms agree. Since $x(1-x)=(d+1)/4$ is divisible by $\ell$, the product of the norms is less than $1$, and hence each is less than $1$. The ultrametric inequality applied to $x+(1-x)=1$ gives a contradiction. [Divisibility of the norm](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l47-parametersdvd_norm_c%E2%82%80) · [Lean source · $\ell\mid N_1$](/?file=src%2FNew%2FSelmer%2FThickSpacing.lean&view=source&end=72#L61)

If $\ell\nmid N_1$, the primality of $d$ gives $\ell=d$. Since $N_1$ is prime to $\ell$, the action of $g'g^{-1}$ on the $N_1$-th roots of unity is raising to some $\ell^n$-th power. Both thick places have class $-1$ modulo $N_0$, so the ratio has class $1$. Opposite CM signs would then give $d^n\equiv-1\pmod{N_0}$ by the place-ratio formula. The choice of parameters excludes this congruence, so the signs agree. [Residue class of a thick place](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l34-dataplaceclass_of_thick) · [Lean source · $\ell=d$](/?file=src%2FNew%2FSelmer%2FThickSpacing.lean&view=source&end=75#L72) · [Exclusion of $d^n\equiv-1$](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l212-parameterspow_d_ne_neg_one)

[Lean source](/?file=src%2FNew%2FSelmer%2FThickSpacing.lean&view=source&end=75#L64)
