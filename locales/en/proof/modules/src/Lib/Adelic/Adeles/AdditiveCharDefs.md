# Additive characters and Haar measures on the adeles

Let $E$ be a number field. Write $\mathcal O_E$ for its ring of integers, $\mathbb A_{E,f}$ for the finite adele ring and $\widehat{\mathcal O}_E$ for the integral adele ring. Extend $a\mapsto \exp(2\pi i\operatorname{Tr}_{E/\mathbb Q}a)$ to the finite adeles, then choose measures at each place and on the full adele ring. [Proof · Rational approximation in the finite adeles](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l138-exists_sub_mem_ô) · [Proof · A volume-one fundamental domain for the rational points](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean#l92-exists_hasfunddomain)

### L17 fourierChar_eq_one

Write $\mathrm e(t)=\exp(2\pi i t)$. The circle exponential takes the value one exactly on $2\pi\mathbb Z$, so $\mathrm e(t)=1$ is equivalent to $t\in\mathbb Z$. [Lean source · Kernel of the circle exponential](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source&end=17#L17)

### L21 volÔ

Let $r_2$ be the number of complex places and $D_E$ the discriminant. Set the volume of the finite integral part to $c_E=2^{r_2}/\sqrt{|D_E|}$, the reciprocal of the covolume of the ring of integers in Minkowski space. With the corresponding Minkowski measure the two factors give volume one. [Lean source · Normalize the finite integral part](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source&end=21#L19)

### L25 ψf

For $x\in\mathbb A_{E,f}$, rational approximation gives $a\in E$ with $x-a\in\widehat{\mathcal O}_E$. If $b$ represents the same class then $a-b\in E\cap\widehat{\mathcal O}_E=\mathcal O_E$. Hence $\operatorname{Tr}_{E/\mathbb Q}(a-b)$ is an integer, so

$$
\psi_f(x)=\mathrm e\bigl(\operatorname{Tr}_{E/\mathbb Q}a\bigr)
$$

is independent of the representative. For the sum of two residue classes, use the sum of their representatives. Additivity of trace and $\mathrm e(t+u)=\mathrm e(t)\mathrm e(u)$ make $\psi_f$ an additive character. It factors through the discrete quotient $\mathbb A_{E,f}/\widehat{\mathcal O}_E$, so it is continuous. [Proof · Integrality on the diagonal image](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l78-algebramap_mem_ô) · [Lean source · Descend the character through the quotient](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source&end=28#L23)

### L32 stdAddChar

For $x=(x_\infty,x_f)$ put

$$
\psi(x)=\mathrm e\!\left(-\sum_{w\mid\infty}2\Re x_w\right)\psi_f(x_f).
$$

Real part and summation are additive, so the first factor is an additive character of the infinite part. The product still takes addition to multiplication in the circle group and takes zero to one. [Lean source · Product formula for the standard additive character](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source&end=33#L30)

### L37 Polish topology of the complex unitary group

The invertible matrices embed by $g\mapsto(g,g^{-1})$ as a closed subspace of pairs of matrices whose products are the identity. Preservation of $J$ is the continuous equality $g^*Jg=J$. Hence $U(J)$ is closed in this model and inherits a separable, completely metrizable topology. [Polish topology from the closed graph of inversion](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean#l100-%E7%B1%BB%E5%9E%8B%E7%B1%BB%E5%AE%9E%E4%BE%8B-l100 "Starts at the first subsection for these definitions or lemmas") · [Preservation of the form defines a closed subgroup](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean#l252-isclosed_u "Starts at the first subsection for these definitions or lemmas") · [Lean source · Complex unitary group instance](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source&end=37#L37)

### L39 Local compactness of the complex unitary group

The complex matrix space is finite-dimensional Euclidean space. The preceding closed embedding realizes the invertible matrices and the subgroup preserving $J$ as closed subspaces of locally compact spaces. Thus $U(J)$ is locally compact. [A closed subgroup inherits local compactness](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FValuationPair.lean#l252-isclosed_u "Starts at the first subsection for these definitions or lemmas") · [Lean source · Complex unitary group instance](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source&end=39#L39)

### L41 Normalized measure on a local field

The local ring of integers $\mathcal O_w$ is compact and open and contains zero, so it has finite, strictly positive measure. Choose additive Haar measure on the local field with $\mathcal O_w$ of volume one. [Lean source · Normalize by the compact open ring of integers](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source&end=42#L41)

### L44 Local field measure is additive Haar measure

The preceding construction scales additive Haar measure by a positive factor, preserving translation invariance and local finiteness. [Lean source · Additive Haar measure instance](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source&end=44#L44)

### L46 volume_LocInt

The normalization uses $\mathcal O_w$ as its reference set, so $\operatorname{vol}_w(\mathcal O_w)=1$. [Lean source · Volume one of the reference set](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source&end=46#L46)

### L48 volÔ_ne_zero

The field discriminant is nonzero, so $\sqrt{|D_E|}>0$. Also $2^{r_2}>0$. Taking their quotient gives $c_E>0$. [Lean source · The nonzero discriminant gives a nonzero normalization constant](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source&end=48#L48)

### L50 Normalized measure on the finite adeles

The subgroup $\widehat{\mathcal O}_E$ is compact and open and contains zero. First choose additive Haar measure giving it volume one, then multiply the measure by $c_E$. [Lean source · Normalize at the compact open subgroup and scale by the discriminant factor](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source&end=51#L50)

### L53 Finite adele measure is additive Haar measure

The factor $c_E$ is finite and strictly positive. Scaling by such a factor preserves additive Haar measure, so the measure in L50 is additive Haar. [Lean source · Positive scaling preserves the Haar property](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source&end=53#L53)

### L57 volume_Ô

Evaluate the chosen finite adele measure on $\widehat{\mathcal O}_E$. The original normalized measure gives one. Multiplying by $c_E$ gives $\operatorname{vol}_f(\widehat{\mathcal O}_E)=c_E$. [Lean source · Evaluate on the reference set](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source&end=58#L55)

### L60 ψf_eq

When $x$ is the diagonal image of $a\in E$, use $a$ itself as the representative for computing $\psi_f(x)$. Hence $\psi_f(a)=\mathrm e(\operatorname{Tr}_{E/\mathbb Q}a)$. [Lean source · Recover the trace formula on diagonal points](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source&end=61#L60)

### L63 ψf_of_mem

If $x\in\widehat{\mathcal O}_E$, its class in the quotient is zero. Take the representative $a=0$ to get $\psi_f(x)=\mathrm e(0)=1$. [Lean source · Integral adeles map to the zero class](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source&end=63#L63)

### L65 Sigma-finiteness of finite adele measure

The finite adele ring is locally compact and second countable. Choose a compact neighborhood of zero. Translates of its interior cover the ring, and the Lindelöf property gives a countable subcover. Haar measure is finite on compact sets, so it is $\sigma$-finite. [Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source#L65)

### L67 Derived instances L67

The finite adeles form a restricted product with respect to the local rings of integers. For each finite exceptional set, the part with integral coordinates elsewhere is a countable product of second-countable spaces. It is open because the local integer rings are open. There are countably many finite exceptional sets, so the union of their countable bases is a countable base for the whole space. Distinct finite adeles are separated in a local coordinate, so the space is Hausdorff. Taking the product with finitely many copies of the complex plane preserves second countability and the Hausdorff property. [Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source#L67)

### L69 Derived instances L69

The infinite part is a finite product of complex planes. Both parts are locally compact, second-countable and Hausdorff, so the product has these properties and admits a compatible complete separable metric. Both factors have the Borel measurable structure. By second countability the Borel structure on the product equals the product measurable structure. Addition, negation and multiplication are continuous componentwise, giving a topological ring. Singletons are closed and hence measurable. [Lean source](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source&end=70#L69)

### L72 Sigma-finiteness of full adele measure

The infinite part is a finite-dimensional complex coordinate space, and a countable cover by bounded boxes of finite Lebesgue measure shows that its measure is $\sigma$-finite. Taking their products with a countable finite-measure cover of the finite part gives a $\sigma$-finite cover of the full adele space. [Lean source · Sigma-finiteness of the product measure](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source&end=72#L67)

### L74 isAddHaarMeasure_𝔸

The additive group of the adeles is the product of the additive groups of the infinite and finite parts. The product of their additive Haar measures is additive Haar measure on the full group. [Lean source · Product of additive Haar measures](/?file=src%2FLib%2FAdelic%2FAdeles%2FAdditiveCharDefs.lean&view=source&end=74#L74)
