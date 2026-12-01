# Chosen places, principal congruence levels, and stabilizer orders

Put $g=g_0g_1$, where $g_0,g_1$ are the two distinct primes in the data. The chosen places are the prime ideal factors of the algebraic integer $\bar\pi_G$, with $\pi_G\bar\pi_G=g$. Above each $g_i$ they consist of one member of every conjugate pair. [Definitions of the chosen places and the two primes](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l37-datapigbar "Starts at the first subsection for these definitions or lemmas") · [Proof · Select one place from each conjugate pair](/proof/notes?file=src%2FNew%2FData%2FWeilDataOfE.lean#l178-parametersnonempty_infiniteplace_equiv_finplace)

The criterion for trivial stabilizers at congruence level produces an algebraic integer from the matrix trace. Divisibility bounds its norm from below when it is nonzero, while the infinite embeddings give an upper bound. [Proof · Rule out nontrivial stabilizers using the trace and the residue field norms](/proof/notes?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean#l289-issignedframeforeq_one_of_congr_large_norm)

The upper bounds for the rank and the number of places follow from the exponential scales in the data. [Proof · Upper bound on the final rank](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l161-末端秩的界) · [Proof · Upper bound on the number of infinite places](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l155-datahaslogbound_f)

The congruences for the chosen places also control their residue fields and the orders of the tame characters. [Proof · Construct a character of the residue field](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l70-dataexists_residue_char_of_order) · [Proof · Extend to an automorphic character](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l89-dataexists_char_hasweight)

## Places and their residue fields

### L18 Data.chosenEquiv

Fix $i$. We have $g_i\equiv1\bmod N_1d$ and $\bar\pi_G\pi_G=g_i g_{1-i}$, where the second prime is coprime to $g_i$. With $a=\bar\pi_G$ and $p=g_i$, apply the bijection between infinite places and finite places containing both $a,p$. This supplies the chosen equivalence. [Lean source · Apply the bijection to this prime and algebraic integer](/?file=src%2FNew%2FData%2FChosenPlaceLevels.lean&view=source&end=19#L17)

### L23 Data.card_chosenPlace

The preceding bijection identifies the chosen places above each $g_i$ with the infinite places. There are $f$ infinite places by definition, so there are $f$ chosen places in each group. [Lean source · A bijection preserves finite cardinality](/?file=src%2FNew%2FData%2FChosenPlaceLevels.lean&view=source&end=24#L21)

### L26 Data.v_N_eq_exp_neg_one

The level prime $N$ satisfies $N\equiv1\bmod N_1d$, so $N\nmid N_1d$. For a place $w$ above $N$, the calculation for unramified primes gives $\operatorname{ord}_w(N)=1$. In the completion its multiplicative valuation is $\exp(-1)$. [Proof · Valuation of an unramified prime](/proof/notes?file=src%2FNew%2FData%2FWeilDataOfE.lean#l100-parametersintvaluation_p) · [Lean source · Apply the valuation formula at a place above $N$](/?file=src%2FNew%2FData%2FChosenPlaceLevels.lean&view=source&end=28#L26)

### L30 Data.intValuation_pi

The algebraic integer $\pi$ satisfies $\pi\bar\pi=N$. If $\pi\in w$, then $N\in w$, with $N$ of order one there. Apply the valuation formula for $a\bar a=pc$ with $a=\pi$, $p=N$, and $c=1$ to get $\operatorname{ord}_w(\pi)=1$. [Proof · Valuation of an algebraic integer and its conjugate](/proof/notes?file=src%2FNew%2FData%2FWeilDataOfE.lean#l170-parametersintvaluation_eq_of_mul_star) · [Lean source · Take the coprime cofactor to be $1$](/?file=src%2FNew%2FData%2FChosenPlaceLevels.lean&view=source&end=32#L30)

### L36 Data.chosenGroupOrder

Put $M_k=\prod_{w\ \mathrm{chosen}}|\mathrm{GL}_{rt}(\mathbb F_w)|$. This is the order of the product of the finite general linear groups at the chosen places. The common denominator budget uses this integer, which is divisible by the corresponding orders for smaller ranks. [Lean source · Product of the group orders at the chosen places](/?file=src%2FNew%2FData%2FChosenPlaceLevels.lean&view=source&end=36#L34)

### L38 Data.prod_q_chosenPlace

Each residue field above $g_i$ has $g_i$ elements. Group the chosen places according to $i=0,1$, with $f$ factors in each group. Hence $\prod_{w\ \mathrm{chosen}}q_w=g_0^f g_1^f=g^f$. [Lean source · Group by the two primes and substitute their residue field sizes](/?file=src%2FNew%2FData%2FChosenPlaceLevels.lean&view=source&end=39#L38)

### L44 Data.chosenLevel

Inside the standard maximal compact subgroup of the finite adelic unitary group, require reduction to the identity at every chosen place. This is the principal congruence level modulo $\overline{\pi_G}$. [Lean source · Principal congruence subgroup at the chosen places](/?file=src%2FNew%2FData%2FChosenPlaceLevels.lean&view=source&end=44#L41)

### L46 Data.isChosen_star_iff

If $w\mid g_i$, the relation $\bar\pi_G\pi_G=g_i g_{1-i}$ and coprimality of the other prime with $g_i$ imply that the product has order one at this place. Both factors are integral, so $w$ contains exactly one of the two factors $\bar\pi_G,\pi_G$. Its conjugate contains $\bar\pi_G$ precisely when the original place contains $\pi_G$. Thus $\bar w$ is chosen exactly when $w$ is unchosen. [Proof · Exactly one of the conjugate integers is divisible by the prime ideal](/proof/notes?file=src%2FNew%2FData%2FWeilDataOfE.lean#l164-parametersstar_mem_iff) · [Lean source · Apply the criterion to the chosen places](/?file=src%2FNew%2FData%2FChosenPlaceLevels.lean&view=source&end=47#L46)

## Principal congruence levels and stabilizers

### L51 Data.card_GL_dvd_chosenGroupOrder

Assume $h\le rt$ and embed the $h$ coordinates into the $rt$ coordinates. Extend each element of $\mathrm{GL}_h(\mathbb F_w)$ by the identity on the complementary coordinates. This is an injective homomorphism into $\mathrm{GL}_{rt}(\mathbb F_w)$. Taking the product over the chosen places gives an inclusion of finite groups. The source group order divides the target group order, which is $\mathrm{chosenGroupOrder}$ by definition. [Lean source · Extend the matrices, take the product, and apply divisibility of group orders](/?file=src%2FNew%2FData%2FChosenPlaceLevels.lean&view=source&end=54#L49)

### L56 Data.isConjApart_chosen

A place from both groups would have residue field size both $g_0$ and $g_1$, contradicting their distinctness. Thus the map from the two groups of chosen places is injective. The conjugacy criterion above also excludes the conjugate of each chosen place, so the chosen set and its conjugate are disjoint. [Lean source · The two groups are disjoint and no chosen place has a chosen conjugate](/?file=src%2FNew%2FData%2FChosenPlaceLevels.lean&view=source&end=57#L56)

### L59 Data.range_chosen

Every value of the combined map contains $\bar\pi_G$ by definition. Conversely, a place $w$ containing $\bar\pi_G$ also contains $\bar\pi_G\pi_G=g_0g_1$ and therefore contains at least one $g_i$ by primality. Thus $w$ belongs to the chosen group above that prime. [Lean source · Unpack the chosen places and the primes they lie above](/?file=src%2FNew%2FData%2FChosenPlaceLevels.lean&view=source&end=60#L59)

### L62 Data.principalLevel_le_chosenLevel

If $\bar\pi_G\mid a$, every chosen place contains $a$. The principal congruence subgroup modulo $a$ reduces to the identity at these places, so it lies in the level defined by those reductions. [Lean source · Divisibility of generators gives the local congruences](/?file=src%2FNew%2FData%2FChosenPlaceLevels.lean&view=source&end=63#L62)

### L67 Data.classAut_eq_bot_of_le_chosenLevel

Put $X=\log x$, $B=\log b$, and $n_m=D.n(D.m)$. Suppose $K$ is contained in the chosen principal congruence level and that the ambient rank satisfies $h\le2n_m$. The trivial-stabilizer lemma for definite unitary spaces requires $(2h)^{[E:\mathbb Q]}<\prod_w q_w$, with the product over the chosen places. Since $[E:\mathbb Q]=2f$ and $\prod_w q_w=g^f$, it suffices to have $(4n_m)^2<g$.

The scale bounds give $n_m\le e^{5.5X+12}$, $g\ge e^{20B}$, and $B\ge10^{12}X$. Thus $\log((4n_m)^2)\le11X+24+\log 16<20B$, using $X\ge1$. The chosen finite places are distinct and $E$ has more than $1$ infinite place. All hypotheses of the lemma hold, and the stabilizer at every finite adelic point is trivial. [Lemma · Stabilizers from the rank and the product of residue field sizes](/proof/notes?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean#l328-classaut_eq_bot) · [Lemma · Bounds on the rank and the two primes](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l161-%E6%9C%AB%E7%AB%AF%E7%A7%A9%E7%9A%84%E7%95%8C "Starts at the first subsection for these definitions or lemmas") · [Lean source · Substitute the strict size inequality](/?file=src%2FNew%2FData%2FChosenPlaceLevels.lean&view=source&end=70#L65)

### L75 Data.card_classAut_dvd_chosenGroupOrder

Let the rank satisfy $h\le2n_m$ and suppose $K\subseteq K_f$. If $\gamma$ stabilizes the finite adelic point $g'K$, then $g'^{-1}\gamma g'\in K$. Reduce at each chosen place to get a homomorphism from the stabilizer to $\prod_w\mathrm{GL}_h(\mathbb F_w)$. If all reductions are the identity, then $g'^{-1}\gamma g'$ lies in the chosen principal congruence level, and the preceding lemma gives $\gamma=1$. Hence the homomorphism is injective and the stabilizer order divides the product order.

Also $2n_m\le rt$. Indeed, $n_m\le e^{5.5X+12}$ and $rt=5r^2\ge5e^{10X}$. The lower bound for $X$ gives $2e^{5.5X+12}\le5e^{10X}$. Thus $h\le rt$, and the divisibility result for the matrix group orders gives divisibility of the stabilizer order into $\mathrm{chosenGroupOrder}$. [Lean source · Conjugate, reduce, prove the kernel trivial, and compare the group orders](/?file=src%2FNew%2FData%2FChosenPlaceLevels.lean&view=source&end=79#L72)

### L81 Data.IsChosen.not_star

If $w$ is chosen, $w$ lies above some $g_i$. The conjugacy criterion shows that $\bar w$ is unchosen. [Lean source · Use the conjugacy criterion at the prime below](/?file=src%2FNew%2FData%2FChosenPlaceLevels.lean&view=source&end=82#L81)

## Local characters and size bounds

### L86 Data.omega_zpow_ne_one

At an unchosen place, $\omega_w=1$, so all powers are trivial. At a chosen place, the order of $\omega_w$ is $M_\omega$. Since $2^s=m^{22}$ and $m\ge2$, we have $8m<m^{22}\le N_1d\le M_\omega$. For $0<|n|\le8m$, the order $M_\omega$ does not divide $n$. Hence $\omega_w^n$ is nontrivial. [Lean source · Translate nontriviality into divisibility by the order](/?file=src%2FNew%2FData%2FChosenPlaceLevels.lean&view=source&end=90#L84)

### L92 Logarithmic bound for the twist modulus

Put $X=\log x$, $B=\log b$, and $W=\log x_1$. The scale conditions give $X\le W/10^6\le B^{1/6}/10^6$ and $N_0,d\le P.c\le\log B/10^{12}$. Hence $\log(N_0d)\le2\log B\le2\sqrt B$. From $s\le32X$ and $X\ge1$ we obtain $s+6\le38X$. Therefore

$$
\log M_\omega=(s+6)\log(N_0d)
\le\frac{76}{10^6}\,B^{2/3}\le B/9.
$$

Equivalently, $M_\omega\le e^{B/9}$, which is the stated logarithmic upper bound. [The parameter constant bounds $N_0,d$](/proof/notes?file=src%2FNew%2FData%2FMagnitudes.lean#l21-datac_ge) · [Lean source · Combine the logarithmic bounds for the modulus](/?file=src%2FNew%2FData%2FChosenPlaceLevels.lean&view=source&end=93#L92)

### L95 Logarithmic bound for the group order

The number of invertible matrices over $\mathbb F_w$ is at most the total number $q_w^{(rt)^2}$ of matrices. Therefore

$$
\log\mathrm{chosenGroupOrder}
\le(rt)^2\sum_w\log q_w
=(rt)^2 f\log g.
$$

The scale bounds give $r\le e^{5X+3}$, $t\le e^{5X+8}$, $f\le e^{11X+(\log B)/5+P.c}$, and $\log g\le22B\le e^{\log B+4}$. Multiplying gives an upper bound of $e^{31X+26+(6/5)\log B+P.c}$. Since $X\ge100\log B$, $\log B\ge10^{12}P.c$, and $\log B\ge1$, the extra term $26+(6/5)\log B+P.c$ is at most $X$. The logarithm of the group order is nonnegative, so its absolute value is at most $e^{32X}$. [Lemma · Count all matrices to bound the number of invertible ones](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l363-card_gl_le) · [Lean source · Use the bounds on ranks, places, and prime sizes](/?file=src%2FNew%2FData%2FChosenPlaceLevels.lean&view=source&end=98#L95)
