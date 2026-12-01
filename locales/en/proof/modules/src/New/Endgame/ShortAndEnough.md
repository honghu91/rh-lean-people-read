# Short forms and a nearly spanning family of rows

Fix admissible data $D$. In the notation of the main proof, $A$ is the truncation order, $T$ and $W$ count the top and thick positions, $H$ is the main height, $r$ is the remainder, and we set $\mathcal B=fA(\log b)^3$ and $\ell=\mathcal B\log b$. Write $\mathcal C,\mathcal C_{\rm ram},\mathcal R$ for the column, ramified column, and row spaces, respectively. Their relevant dimensions are $d_{\mathcal C}=\dim\mathcal C$ and $D_0=\dim\mathcal R$. [Admissible data and the remainder](/proof/grh#参数与余项恒等式)

## Local exponents and rational scaling

### L21 exists_rat_log_eq_and_padic_norm_eq

**Proposition.** Suppose the integer exponents $g_p$ vanish outside a finite set $T$ of primes. There is a positive rational number $q$ such that $\log q=\sum_{p\in T}g_p\log p$ and, for every prime $\ell$, $|q|_\ell=|\ell|_\ell^{g_\ell}$.

**Proof.** Take $q=\prod_{p\in T} p^{g_p}$. The factors are positive, so their real logarithms add. For a fixed $\ell$, the factors with $p\ne\ell$ are units in the $\ell$-adic field, with absolute value $1$. The $\ell$-adic absolute value therefore comes from $\ell^{g_\ell}$ alone. If $\ell\notin T$, both sides equal $1$. [Lean source · The finite product and the local units](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=26#L19)

## Row heights and prime sums

### L32 Data.mainHeight

Write $\mathsf U=D.\mathrm{dirCost}$ for the directional cost. Each of the $m$ lifting steps counts $k$ directions, giving the total main height $H=mk\mathsf U$. [Lean source · Main height](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=32#L30)

### L36 Data.mainAsk

Write $\bar w=f^{-1}\sum_\tau \log w(\tau)$, where $w$ is the nominal weight. The main term of the prime sum common to all top positions is $A_{\rm main}=A(\log A-1-\ell_d-\bar w)$, with $\ell_d=\mathrm{chowlaSelbergConst}(d)$. [Lean source · The common main term of the prime sum](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=37#L34)

### L42 Data.remainder

At each top position $\tau$, compute $\operatorname{Ask}(A,\tau)-A_{\rm main}$ and sum over all top positions. The sum of these differences is the remainder in the height bound. [Lean source · Definition of the remainder](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=42#L39)

### L48 Data.heightPerRow_le

Let $h_0$ be the row height before scaling. Then $h_0\le H-mr+\mathcal B$. The main proof starts from Stirling's bound for jet sizes and expands the lower endpoint of the window for the level prime. The terms $mA(\bar w+G_0)$ cancel, and the scale inequalities bound the remaining terms. [Proof of the row height bound](/proof/grh#行高与层素数的选取) · [Lean source · Full derivation](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=70#L44)

### L74 Data.abs_mainHeight_add_remainder_le

**Proposition.** $|H|+m|r|\le b^2x^{99}$.

**Proof.** Let $w$ be the nominal weight and set $A_\tau(y)=\sum_{1\le\nu\le A}\lambda_{d,1}(\nu)(y/\nu-w(-\nu\tau))_+$. Since $w\ge0$ and $0\le\lambda_{d,1}(\nu)\le2\nu$, each summand has absolute value at most $2|y|$. Hence $|A_\tau(y)|\le2A|y|$. Apply this bound to $A_\tau(A)$ and to $A_\tau(w(\tau))$ in the directional cost. Let $w_0(\tau)$ be the initial integral weight and $J_j$ the size of a jet of order $j$. The triangle inequality gives the following bounds.

$$
\begin{aligned}
|H|&\le mk\sum_{\tau}
 \bigl(|J_{w_0(\tau)}|+2A|w(\tau)|\bigr),\\
m|r|&\le mT\bigl(2A^2+|A_{\rm main}|\bigr).
\end{aligned}
$$

Expand $J_j=\log(j!)-j\log(\Omega/g)$ and $A_{\rm main}=A(\log A-1-\ell_d-\bar w)$, where $\ell_d=\mathrm{chowlaSelbergConst}(d)$. The definition of $P.c$ gives $|\ell_d|\le P.c$. Apply the logarithmic scale comparisons for the data to the terms above to bound the total by $\le b^2x^{99}$. This last step uses the project's `HasLogBound` comparison lemma. [Definitions of the nominal weight and prime sum](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l134-datanominalweight "Starts at the first subsection for these definitions or lemmas") · [Lean source · Estimate the terms and compare the scales](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=82#L72)

### L86 Data.remainder_eq

Express $r$ as $A\{W[R_{d,M}(x)-R_{d,M}(x_1)]+TR_{d,1}(x_1)\}$. The main proof counts residue classes, handles the two truncation scales, and uses $f=T\varphi(M)$ to cancel the common main terms. [Proof of the remainder identity](/proof/grh#参数与余项恒等式) · [Lean source · Count positions, evaluate the weighted sums, and cancel the main terms](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=112#L84)

## Obtaining rows from columns

### L116 Data.scaledInclusion

Let $c_N$ be the nonzero scalar in the seesaw identity. The map $i_N$ includes a ramified column into the column space and multiplies it by $c_N$. [Lean source · Scaled inclusion](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=116#L114)

### L120 Data.projectedPoincare

For a translate $s\in\mathcal G$, send the ramified column through $i_N$ and the Poincaré map into the space of forms at the main level. Then translate by $s$, project to the row space, and multiply by $|\mathcal G|$. The composite is $|\mathcal G|e_0s\mathcal P i_N$. [Lean source · From ramified columns to rows](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=121#L118) · [Definition of the Poincaré map](/proof/notes?file=src%2FNew%2FFilling%2FFillingTheorem.lean#l13-datapoincare)

### L125 Data.integralRamified

A ramified column belongs to this set precisely when it lies in the integral column lattice at scale $1$ for every rational prime $\ell$ and every embedding place above that prime. [Lean source · Integrality at each place](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=126#L123)

### L130 Data.IndexLe

A finite family $(y_i)$ has integrality index at most $\delta$ if there are local losses $e_\ell$ whose sum over each finite set of indices is at most $\delta$, with the following property. For every prime $\ell$ and every embedding $\iota$ above it, and for each twist $\vartheta$ whose level norm is coprime to $\ell$, there is a local integral matrix $U$ such that $|\iota(\det U)|_\ell\ge e^{-e_\ell}$. The image under $\Theta_\vartheta$ of each combined row $\sum_kU_{ik}y_k$ is integral at $\iota$. [Lean source · Local linear combinations and the total index condition](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=132#L128)

### L138 Data.short_forms

**Proposition.** There is a positive rational $q>0$ and a family of maps $B_s=q\,|\mathcal G|e_0s\,\mathcal P(c_N\cdot)$. A set $S$ of everywhere integral columns spans $\mathcal C_{\rm ram}$. For each $\phi\in S$, the untwisted lift of $B_s\phi$ has squared norm at most $\exp(H-mr+\ell)$ under every complex automorphism. For every finite set $J$ of translates, any finite family of rows drawn from the union of $B_s(\mathcal C_{\rm ram,int})$ over $s\in J$ has integrality index at most $|J|d_{\mathcal C}\mathcal B$.

**Proof.** Choose a spanning set of everywhere integral ramified columns. The factor $q=\prod_p p^{\lfloor a_p-g_p\rfloor}$ controls both the complex norms and the integrality at finite places. At the complex embeddings, $2\log q$ offsets the local gains in the lifts. The row height bound and the budget control the remaining terms. At finite places, use local divisibility submodules to obtain matrices of linear combinations. Use the seesaw identity to transfer the combinations to the row space, then combine the matrices for the translates. The logarithmic determinant losses sum over the primes to at most $|J|d_{\mathcal C}\mathcal B$. The main proof derives both estimates term by term. [Proof of the ramified-column, scaling, and integrality bounds](/proof/grh#短向量的构造) · [Lean source · Combine the complex and local bounds](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=168#L134)

### L173 Data.enough_forms

**Proposition.** The column and row spaces have positive dimension. There is a set $J$ of translates satisfying $|J|d_{\mathcal C}\le5D_0\log(1+b^2)$ such that the sum of the projected Poincaré images has dimension at least $(1-4/b^2)D_0$.

**Proof.** The column coordinates give the nontriviality of $\mathcal C$. The filling theorem gives positive row dimension. Apply the filling theorem to the maps from the full column space that first apply a ramification operator and then project to the row space. Apply the lemma on few translates with $\eta=b^{-2}$. The resulting subspace is spanned by the images of the selected maps. The ramification operators take values in $\mathcal C_{\rm ram}$, so each image from the full column space is contained in the image of the corresponding `projectedPoincare`. These inclusions preserve the lower bound on the dimension of the span. [Lean source · Column coordinates, row dimension, and image inclusions](/?file=src%2FNew%2FEndgame%2FShortAndEnough.lean&view=source&end=178#L170) · [Positive row dimension](/proof/notes?file=src%2FNew%2FFilling%2FFillingTheorem.lean#l45-datafinrank_rows_ne_zero) · [Derivation of the bound on the number of translates](/proof/grh#独立行向量的共体积上界)
