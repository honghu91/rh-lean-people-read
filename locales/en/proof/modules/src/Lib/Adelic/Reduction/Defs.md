# Lattice-point integrals, quotient measures, and the Petersson inner product for adelic unitary groups

### L23 Derived instance L23

Both factors in $G=G_\infty\times G_f$ have their Borel measurable structures and countable topological bases. Multiplication and inversion are continuous, hence Borel measurable. The Borel structure on $G\times G$ is the product measurable structure, so joint multiplication gives `MeasurableMul₂` and inversion gives `MeasurableInv`. [Lean source](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source#L23)

### L33 Product Haar measure

At infinity use compact-dual normalization of Haar measure. On the finite part normalize Haar measure so that the standard compact open subgroup has volume $1$. The product is Haar measure on the full adelic unitary group. [Lean source · Taking the product Haar measure on the direct product](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=33#L30)

### L35 Decomposition of Haar measure into countably many finite measures

Write the Haar measure of the adelic group as a countable sum of finite measures. The group has a countable compact cover. Subtract the preceding compact sets from each set in the cover to form disjoint measurable pieces, each having finite measure. [Lean source · Obtaining a countable decomposition into finite measures from the existing Haar measure](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source#L35)

### L40 Space.quotMeasure

Give the rational subgroup $\Gamma$ counting measure and take a measurable cutoff for its left action. Weight Haar measure on the group by the cutoff to compute integrals of left $\Gamma$-invariant functions on $\Gamma\backslash G$. This weighted measure is denoted $\texttt{V.quotMeasure}$ in Lean. [Lean source · Defining the quotient integration measure by a cutoff weight](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=40#L37)

### L48 encard_hermitian_le

Fix a compact set $B$ of adelic matrices. Let $\mathcal H_x$ consist of rational Hermitian matrices $H$ whose entries, after multiplying each by $2_\infty^{-(x_i+x_j)}$, form a matrix in $B$. Choose $\vartheta\in E$ with $\vartheta-\bar\vartheta\ne0$. The map

$$
\mathcal H_x\times\mathcal H_x\longrightarrow\operatorname{Mat}_n(E),\qquad
(H,H')\longmapsto H+\vartheta H'
$$

is injective. If two images agree, take conjugate transposes and subtract to get $(\vartheta-\bar\vartheta)(H'_1-H'_2)=0$. The second components agree, and then the first components agree. Applying the same scaling to the image puts it in the compact set $B+\vartheta B$. Counting all rational matrices in the scaled box gives

$$
|\mathcal H_x|^2\le C_0\,2^{2d\sum_{i,j}(x_i+x_j)_+},
\qquad d=\#\{v\mid\infty\}.
$$

The right-hand side is finite, so taking square roots gives the required bound $C_0^{1/2}2^{d\sum_{ij}(x_i+x_j)_+}$. [Mathematical proof · Counting rational points in a scaled box](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean#l201-encard_le_of_dyadic_box) · [Lean source · Injecting pairs of Hermitian matrices into the full matrix space and taking a square root](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=59#L45)

### L63 Space.ideleAbs_det_x

Let $X$ be the frame putting the rational Hermitian matrix $J$ into standard adelic Gram form. Take determinant moduli in $X^*JX=J_{\rm std}$. Conjugation preserves adelic absolute value. The rational determinant $\det J$ has modulus $1$ by the product formula, and the standard determinant also has modulus $1$. Hence $|\det X|_{\mathbb A}^2=1$, and positivity gives $|\det X|_{\mathbb A}=1$. [Lean source · Taking determinants and adelic absolute values on both sides of the Gram identity](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=65#L63)

### L73 Space.lintegral_encard_ne_top

Let $V=(J,X)$ have rank $n$ and let $\Omega$ be a compact set of adelic matrices of size $n\times r$. We prove

$$
\int_{\Gamma\backslash G}
\#\{\xi\in\operatorname{Mat}_{n\times r}(E):(XgX^{-1})^{-1}\xi\in\Omega\}\,dg<\infty .
$$

In rank zero the group is trivial and has finite Haar measure, and the matrix set has at most one element. Suppose now $n>0$ and $2r<n$. Let $d$ be the number of infinite places and put $D_x=\operatorname{diag}(2_\infty^{x_i})$ and $a_+=\max(a,0)$. The count is a countable sum of measurable indicators, and rational left translations permute the rational matrices indexing it. [Lean source · The lattice-point integral and the rank condition](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=75#L67)

**Reduced bases and lattice-point counts.** Apply adelic reduction to $y=Xg$ to choose a rational basis $Y$ and an integer vector $x$ with $B=y^{-1}YD_x^{-1}$ in a fixed compact set and $\sum_i x_i\le c$. The sum bound uses $|\det y|_{\mathbb A}=1$. If $(XgX^{-1})^{-1}\xi\in\Omega$, then $y^{-1}\xi\in X^{-1}\Omega$, and

$$
D_xY^{-1}\xi=B^{-1}y^{-1}\xi
$$

lies in a fixed compact set. Use $Y^{-1}\xi$ as the new rational variable. Counting in the resulting compact box bounds the number of points by $C_1\,2^{2drQ}$, where $Q=\sum_i(-x_i)_+$. [Mathematical proof · A compact set of reduced adelic bases](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMahlerForms.lean#l54-exists_iscompact_profilebases) · [Mathematical proof · Counting in a scaled box](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean#l201-encard_le_of_dyadic_box) · [Lean source · Injecting the original lattice points into the basis coordinates](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=101#L94)

**Producing many bases at the same scale.** For each pair $i,j$ choose a rational entry $u_{ij}$ such that $2_\infty^{-(x_i-x_j)_+}u_{ij}$ is integral at the finite places and has absolute value less than $1$ at all infinite places. When $x_i\le x_j$, the conjugate bound on an algebraic integer forces $u_{ij}=0$. Thus $A=I+u^{\mathsf T}$ is unit triangular in the order induced by $x$. The entries of $D_x A D_x^{-1}$ have a uniform adelic box bound and its determinant is $1$, so the matrices lie in a compact set. For the new basis $YA$ the normalized matrix is $B D_x A D_x^{-1}$ and belongs to a common compact set $M'$. Enlarge $M'$ to contain the original compact set for $B$. The counting form of Minkowski's first theorem bounds the number of admissible $u$ from below by

$$
C_2^{-1}\,2^{2dU},\qquad U=\sum_{i,j}(x_i-x_j)_+,
$$

distinct choices of basis at the same exponent vector $x$. [Mathematical proof · Compactness from a determinant lower bound](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMahlerForms.lean#l28-iscompact_setof_le_ideleabs_det) · [Mathematical proof · Minkowski's first theorem with a lattice-point count](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean#l37-minkowski_first) · [Lean source · Injecting the unit triangular perturbations and counting them](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=125#L107)

**Comparing the exponents.** The Gram matrix of a rational basis is nondegenerate, so some permutation $\pi$ has $(Y^*JY)_{i,\pi(i)}$ nonzero at every selected position. The normalized Gram entries range over a compact set. Discreteness of rational elements gives $x_i+x_{\pi(i)}\ge b$ for the nonzero entries. Because $\sum_i x_i\le c$, every paired sum is at most $2c-(n-1)b$, and $\sum_i x_i\ge nb/2$. Put

$$
B_+=\sum_{i,j}(x_i+x_j)_+,\qquad
H=\sum_i\left\lfloor |x_i|/2\right\rfloor .
$$

Replacing $x_j$ by $-x_{\pi(j)}$ changes each summand by a bounded amount, hence $B_+\le U+O(1)$. For the columns with $x_j<0$, sum $(x_i-x_j)_+\ge x_i-x_j$ to get $U\ge nQ-O(1)$, using the lower bound on the sum of exponents. Also $H\le Q+\tfrac12\sum_i x_i\le Q+O(1)$. Since $2r+1\le n$,

$$
2rQ+B_++H\le 2U+O(1),
$$

where the constants are independent of $g,x$. Give each reduced basis weight $C_3\,2^{-d(B_++H)}$ with $C_3$ sufficiently large. The lower bound for the number of bases just constructed and the exponent inequality show that their total weight already dominates the lattice-point count. [Mathematical proof · Compactness of Gram entries](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMahlerForms.lean#l43-exists_compact_gram_entry) · [Lean source · Choosing a permutation from the nonzero determinant](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=98#L94) · [Lean source · Comparing exponents using $2r<n$](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=117#L107)

**Unfolding by Gram matrix.** For each exponent vector $x$ and Gram matrix $J'$ actually occurring, choose a representative basis $Y_0$ and point $g_0$. Every rational basis with this Gram matrix is uniquely $\gamma Y_0$ for a rational isometry $\gamma$. If that basis is reduced at $g$, multiply the normalized basis matrix of $Y_0$ at $g_0$ by the inverse of the normalized basis matrix of $\gamma Y_0$ at $g$. This gives the matrix of $g_0^{-1}\gamma^{-1}g$. It therefore belongs to a fixed compact set $\mathcal K$ coming from $M'(M')^{-1}$. The number of reduced bases is bounded by

$$
\sum_{\gamma\in\Gamma}1_{g_0\mathcal K}(\gamma^{-1}g)
$$

For each $(x,J')$, the orbit-unfolding identity turns the quotient integral of this sum into the volume of $g_0\mathcal K$ in the group. This is $\operatorname{vol}(\mathcal K)<\infty$, uniformly in $x,J'$. For fixed $x$, the Hermitian count gives at most $C_4\,2^{dB_+}$ distinct Gram matrices. With the assigned weight, the factor $2^{dB_+}$ cancels, leaving a constant times

$$
\sum_{x\in\mathbb Z^n}2^{-dH}
=\left(\sum_{a\in\mathbb Z}2^{-d\lfloor |a|/2\rfloor}\right)^n<\infty .
$$

The one-coordinate series is geometric after grouping by sign and parity, since the number of infinite places is positive. Thus the quotient integral of the lattice-point count is finite. [Mathematical proof · Orbit-integral unfolding](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l91-lintegral_orbitmeasure_lintegral) · [Mathematical proof · Counting Hermitian matrices](#l48-encard_hermitian_le) · [Lean source · Choosing representatives and unfolding for each exponent vector and Gram class](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=93#L83) · [Lean source · Counting bases by rational isometries](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=106#L101) · [Lean source · Summing over all integer exponent vectors](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=127#L126)

[Lean source](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=127#L73)

### L129 Space.isFiniteMeasure_quotMeasure

In the preceding lemma take $r=0$ and let $\Omega$ be the entire space of matrices with zero columns. For each $g$ the count is $1$, so finiteness of its integral is finiteness of the total quotient measure. [Lean source · Using matrices with no columns to obtain the constant count $1$](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=131#L129)

### L135 typeKernel

Given parameters $l_v$ at the infinite places, take the finite product of the discrete-series kernels $e_{l_v}(x_v)$ on the infinite component $x=(x_v)_v$. [Lean source · Multiplying the local kernels over the infinite places](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=135#L133)

### L139 realConv

Right-convolve $F$ by $k$ at infinity by defining $(R(k)F)(g)=\int_{G_\infty}k(x)F(g(x,1))\,dx$. [Lean source · Holding the finite part fixed and integrating archimedean right translations](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=139#L137)

### L143 finRightRep

Embed $G_f$ in the full adelic group by $a\mapsto(1,a)$ and restrict the right regular representation. The resulting action of $a$ on $F$ is $g\mapsto F(g(1,a))$. [Lean source · Restricting the representation along the finite adelic inclusion](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=144#L141)

### L148 ThetaKernel

The theta kernel for the two groups comes from a continuous representation $\omega$ and bounded linear functional $\theta$, with value $\theta(\omega(g,h)f)$. Its definition also requires invariance under left translation of $g,h$ by rational points, so it descends to both rational quotient spaces. [Lean source · The representation, continuity, and rational invariance conditions](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=153#L146)

### L159 Space.IsAutomorphic

An automorphic function is continuous and fixed on the left by the rational subgroup $\Gamma$. It is fixed on the right by some open subgroup of the finite adelic group, giving its finite level. [Lean source · The three conditions for automorphy](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=162#L157)

### L164 Space.isAutomorphic_const

A constant function is continuous and is fixed by all left and right translations. Use the whole finite adelic group for its open right stabilizer to get automorphy. [Lean source · Continuity and left and right invariance of the constant function](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source#L164)

### L168 Space.petersson

The Petersson pairing is the integral of $\overline{F(g)}F'(g)$ on the rational quotient. Its convention is conjugate-linear in the first argument and linear in the second. [Lean source · Defining the Petersson pairing](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=168#L166)

### L174 Space.IsForm

A form of type $e$ is a bounded automorphic function fixed by right convolution at infinity by $e$ whenever $e$ is integrable. [Lean source · Boundedness and the convolution fixed-point condition](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=176#L172)

### L182 Space.IsAutomorphic.map₂

Suppose $F,F'$ are automorphic and $\varphi:\mathbb C^2\to\mathbb C$ is continuous. The composition $g\mapsto\varphi(F(g),F'(g))$ is continuous and left-invariant under rational translations. The intersection of the finite levels of $F,F'$ is open and fixes both values, so it fixes the composition. Thus the composition is automorphic. [Lean source · Intersecting the two finite levels](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=185#L180)

### L187 Space.IsAutomorphic.conj

Complex conjugation is continuous. Use it as $\varphi$ on the first argument to obtain automorphy of $\overline F$ from the preceding result. [Lean source · Substituting conjugation into the continuous composition lemma](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source#L187)

### L189 Space.IsAutomorphic.comp_mul_right

For an automorphic $F$, set $F_a(g)=F(ga)$. Right translation is continuous and commutes with left rational translation. If $K$ fixes $F$, then $a_f K a_f^{-1}$ fixes $F_a$ by $g(1,a_fk a_f^{-1})a=ga(1,k)$. Conjugation preserves openness of the subgroup, so $F_a$ is automorphic. [Lean source · Conjugating the finite level for the right translate](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=192#L189)

### L196 Space.IsAutomorphic.eq_zero_of_petersson_self

If $F\in L^2$, then $|F|^2$ is integrable. A zero Petersson self-pairing means the nonnegative function $|F|^2$ has integral zero, so $F=0$ almost everywhere under the quotient measure. The zero set is stable under rational left translation. Quotient unfolding and positivity of Haar measure on open sets give density of the zero set in the whole group. By continuity, $F$ vanishes everywhere. [Mathematical proof · An invariant almost-everywhere property on the quotient holds densely in the group](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l82-dense_of_ae_orbitmeasure) · [Lean source · Obtaining a dense zero set from vanishing of the nonnegative self-pairing](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=201#L194)

### L203 Space.IsForm.isBoundedMeasurable

The definition of a form gives boundedness and continuity. Continuity implies measurability, so a form is bounded and measurable. [Lean source · Combining the two properties supplied by the definition](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=204#L203)

### L206 Space.IsForm.memLp

A bounded measurable form is in $L^\infty$. The quotient measure is finite, so the inclusion for $L^p$ spaces on a finite measure space gives membership in $L^2$. [Lean source · Using finite quotient measure to pass from $L^\infty$ to $L^2$](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=207#L206)

### L209 Space.IsForm.comp_mul_right

Right translation by a finite adelic element preserves automorphy and boundedness. The element $(1,a)$ commutes with every infinite component $(x,1)$ used in convolution, so the right translation commutes with $R(e)$ and preserves its fixed-point condition. [Lean source · Checking automorphy and the convolution fixed-point condition after translation](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=210#L209)

### L214 Space.Form

Forms of type $e$ constitute a complex linear subspace. The zero function has the required properties. Linear combinations preserve continuity and automorphy by continuous composition and are bounded by the triangle inequality. When $e$ is integrable, boundedness makes the convolution integrands integrable. Linearity of the integral preserves the fixed-point condition. The subtype inherits addition, zero, additive inverses, and pointwise complex scaling, giving `AddCommGroup` and `Module ℂ`. [Lean source](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=218#L214)

### L220 Evaluating a form as a function

A form consists of a function with a proof that it satisfies the type conditions. Evaluation uses the underlying function. [Lean source · Evaluating the underlying function](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source#L220)

### L222 Space.peterssonCore

Each form is in $L^2$. Their Petersson pairing is the inner product of the corresponding $L^2$ classes, since changing the representatives almost everywhere leaves the integral unchanged. This gives conjugate symmetry, compatibility with addition and scaling, and nonnegativity of self-pairings. If a self-pairing vanishes, Petersson definiteness on automorphic functions makes the underlying function vanish everywhere. These are the inner-product axioms on the form space. [Mathematical proof · Vanishing of a function with zero self-pairing](#l196-spaceisautomorphiceq_zero_of_petersson_self) · [Lean source · Inheriting the axioms from the $L^2$ inner product and proving definiteness](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=225#L222)

### L227 Normed additive group structure on the form space

The inner-product axioms give the norm $\|F\|=\sqrt{\langle F,F\rangle}$. The usual construction of the norm from the inner product gives the normed additive group of forms. [Lean source · Constructing the norm from the Petersson inner-product axioms](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source#L227)

### L229 Inner product space structure on the form space

With the norm induced by the Petersson pairing, the standard construction from the inner-product axioms gives a complex inner product space. [Lean source · Using the axioms to give the inner-product space instance](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source#L229)

### L232 Space.formRep

Right translation by a finite adelic element preserves forms of type $e$. Thus the subspace is stable under the right regular representation of the finite adelic group. Its restriction is the action on the space of forms. [Lean source · Restricting right translation to the invariant subspace of forms](/?file=src%2FLib%2FAdelic%2FReduction%2FDefs.lean&view=source&end=233#L231)
