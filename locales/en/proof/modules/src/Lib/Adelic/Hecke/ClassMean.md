# Class integrals weighted by stabilizers and change of level

For a group $G$ with left subgroup $\Gamma$ and right level $K$, choose a representative $g_c$ of each double coset. Define the class sum by

$$
\mathrm{classSum}_{\Gamma,K}f=
\sum_{c\in\Gamma\backslash G/K}
\frac{f(g_c)}{|\Gamma\cap g_cKg_c^{-1}|}.
$$

The denominator is the order of the stabilizer of $g_cK$ in $\Gamma$. The class integral is the normalized average given by the weighted sum at a finer right level. [Stabilizer weights in the class sum](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean#l135-classsum)

## Right stabilizers and double cosets

### L22 rightStab

The group $\operatorname{Stab}_R(f)$ consists of elements $k$ satisfying $f(gk)=f(g)$ for every $g$. The identity has this property, and composing two right translations preserves it. If $k$ fixes the function, use $gk^{-1}$ in place of $g$ to see that $k^{-1}$ also fixes it. Thus this is a subgroup. [Lean source · Constructing the stabilizer under right translation](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=23#L21)

### L25 mem_rightStab

By definition, $k\in\operatorname{Stab}_R(f)$ exactly when every $g$ satisfies $f(gk)=f(g)$. [Lean source · Expanding the membership condition for the subgroup](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source#L25)

### L32 classIntegral

Put $K_f=K\cap\operatorname{Stab}_R(f)$. Then

$$
\mathrm{classIntegral}_{\Gamma,K}f
=[K:K_f]^{-1}\mathrm{classSum}_{\Gamma,K_f} f .
$$

The reference level $K$ has normalized volume one. The weight of each class at level $K_f$ has the additional factor $[K:K_f]^{-1}$. [Lean source · Normalizing the class sum by the relative index](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=32#L30)

### L36 HasFiniteType

The finite-type condition requires that $K$ be compact and open, that $\Gamma\backslash G/K$ be finite, and that each $\Gamma\cap gKg^{-1}$ be finite. Thus the class sum is finite and each denominator is a positive integer. [Lean source · The four conditions in the finite-type property](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=40#L34)

[Lean source](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=45#L36)

### L52 surjective_doubleCoset_mk_mul

Given a class in $\Gamma\backslash G/K'$, take an element $g$ of it. Let $x$ be the representative of $g$ in $\Gamma\backslash G/K$, and write $g=\gamma x k$ with $k\in K$. Choose a representative $q$ in $K/(K\cap K')$ so that $k=qk'$ with $k'\in K\cap K'$. Then $g$ and $xq$ have the same class in $\Gamma\backslash G/K'$, proving surjectivity of the map defined by multiplying the representatives. [Lean source · Choosing a double-coset representative and then a representative for the finer right level](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=55#L51)

### L59 smoothInvariants

A smooth invariant function is left $\Gamma$-invariant with an open right stabilizer. This gives an open right level at which one can form its class sum. [Lean source · Defining left-invariant functions with open right stabilizer](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=59#L57)

### L64 exists_transporter

Let $u:\Delta\to G$ be injective with image containing $\Gamma$. Count the $\delta$ with $u(\delta)\in\Gamma$ and $g^{-1}u(\delta)h\in K$. Equivalently count the elements of $\Gamma$ taking $hK$ to $gK$. If their double cosets differ, there are no transporters. Otherwise choose one $\gamma_0$. The set of transporters is exactly $(\Gamma\cap gKg^{-1})\gamma_0$, since multiplying on the right by $\gamma_0^{-1}$ gives an element fixing $gK$. This coset is finite and has the order of the stabilizer. Taking the unique preimage of each transporter under $u$ gives the claimed finite index set and cardinality. [Lean source · Writing the transporter set as a stabilizer coset and taking preimages](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=70#L61)

### L78 card_classAut_out

If $g=\gamma g_c k$ with $g_c$ the chosen double-coset representative, then $gKg^{-1}=\gamma g_cKg_c^{-1}\gamma^{-1}$. Since $\gamma\in\Gamma$, intersecting with $\Gamma$ leaves the two stabilizers conjugate by $\gamma$. Hence their orders agree. [Lean source · Conjugating the stabilizers by the rational left factor $\gamma$](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=80#L78)

### L82 classIntegral_const_mul

If $\beta\in\mathbb C$ is nonzero, then $f$ and $\beta f$ have the same right stabilizer. Factor $\beta$ out of each term in the class sum. The index normalization is the same, giving $\int\beta f=\beta\int f$. If $\beta=0$, both sides vanish. [Lean source · Using the same level for a nonzero scalar and evaluating directly at zero](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=83#L82)

### L86 classIntegral_eq_classSum

If $f$ is right $K$-invariant, we have $K_f=K$ and $[K:K_f]=1$. Thus the definition reduces to the class sum at level $K$. [Lean source · Simplifying the normalizing index when the whole right level fixes the function](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=87#L85)

### L91 apply_doubleCoset_out

Suppose $f$ is left $\Gamma$-invariant and right $K$-invariant. Write $g=\gamma g_c k$ and use both invariances to obtain $f(g)=f(g_c)$. [Lean source · Replacing the value by its value at the double-coset representative](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=91#L89)

### L99 HasFiniteType.of_le

Suppose $K'\subseteq K$ and $K'$ is open. The coset space $K/K'$ of the compact group $K$ is finite and discrete. Each coarse double coset is refined by finitely many of these right-level cosets. Thus $\Gamma\backslash G/K'$ is finite. Each new stabilizer is contained in its old counterpart, hence finite. An open subgroup is closed, making $K'$ compact as a closed subset of $K$. Thus $K'$ still satisfies the finite-type condition. [Lean source · Refining by finitely many cosets and inheriting finiteness of stabilizers and compactness](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=102#L97)

### L108 card_classes_eq_classSum

If each class stabilizer is trivial, all weights equal one. Thus the class sum of the constant function $1$ is the number of double cosets. [Lean source · Simplifying every weight for a trivial stabilizer](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=108#L106)

### L114 classIntegral_mem_nsmul

Suppose every class stabilizer is trivial and $f$ is right $K$-invariant. The class integral reduces to the class sum and is the ordinary sum of one representative value for each double coset. If all values are in $A$, the sum belongs to the $\#(\Gamma\backslash G/K)$-fold Minkowski sum of $A$. [Lean source · Using $f(g_c)\in A$ for each class in the finite sum](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=116#L110)

## Change of level and right translation

### L123 classSum_eq_relIndex_smul

Let $L=a^{-1}K'a\subseteq K$ and let $F(g)$ be the function value at the chosen $\Gamma,K$ double-coset representative of $ga$. Right multiplication by $a$ gives a bijection from $\Gamma\backslash G/K'$ to $\Gamma\backslash G/L$. It preserves point stabilizers because $gK'g^{-1}=(ga)L(ga)^{-1}$. Thus it suffices to analyze refinement from $K$ to $L$. [Lean source · Transporting the new level inside $K$ by right translation](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=132#L120)

Fix an old representative $g_c$ with stabilizer $A_c=\Gamma\cap g_cKg_c^{-1}$. The finer classes lying over it correspond to the orbits of $A_c$ on the finite set $K/L$, where the action is by left multiplication through $g_c^{-1}A_cg_c$. The stabilizer of a point in an orbit $\mathcal O$ is the stabilizer of the corresponding finer class. Orbit–stabilizer gives its reciprocal weight as $|\mathcal O|/|A_c|$. Hence the weights over the old class sum to

$$
\frac{\sum_{\mathcal O}|\mathcal O|}{|A_c|}
=\frac{[K:L]}{|A_c|}.
$$

The function value in each of these terms is $f(g_c)$. Multiply by the value and sum over the old classes to obtain $\mathrm{classSum}_{\Gamma,K'}F=[K:L]\,\mathrm{classSum}_{\Gamma,K}f$. In Lean the finite sets of transporters give the same count. [Lean source · Exchanging the finite counts and the class sum to obtain the relative-index factor](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=135#L127)

[Lean source](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=135#L123)

### L138 classSum_pos

If $f\ge0$, each weighted summand is nonnegative. At a representative with $f(g_c)>0$, the stabilizer is a nonempty finite group, so its reciprocal weight is positive. That summand is strictly positive and hence so is the total sum. [Lean source · Exhibiting a strictly positive term](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=140#L137)

### L142 classSum_one_of_le

When $K'\subseteq K$, take $a=1$ and $f=F=1$ in the change-of-level identity. The class sum of the constant function at the finer level gains a factor of $[K:K']$. [Lean source · Substituting the constant function one into the change-of-level formula](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=143#L142)

### L146 classSum_one_pos

The double-coset set contains the identity class. The constant function $1$ gives a positive contribution there, and all other terms are nonnegative. Thus the class sum is positive. [Lean source · A positive contribution from the identity double coset](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=146#L145)

### L149 classIntegral_eq_classSum_mul

Let $f$ be left $\Gamma$-invariant and assume $K'\subseteq K$ and $L=a^{-1}K'a\subseteq K_f=K\cap\operatorname{Stab}_R(f)$. Since $L$ is open, so is $K_f$. Apply the change-of-level formula with reference level $K_f$ to find

$$
\mathrm{classSum}_{\Gamma,K'}(f(\,\cdot\,a))
=[K_f:L]\,\mathrm{classSum}_{\Gamma,K_f}f.
$$

At reference level $K$, apply the formula to the constant function $1$, first with translate $a$ and then with the identity translation. The common positive factor $\mathrm{classSum}_{\Gamma,K}1$ cancels, giving $[K:L]=[K:K']$. By $[K:L]=[K:K_f][K_f:L]$, dividing the displayed identity by $[K:K']$ gives exactly $\mathrm{classIntegral}_{\Gamma,K}f$. [Lean source · Finding the denominator with the constant function and multiplying indices](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=156#L148)

### L158 classIntegral_eq_of_le

If $K'\subseteq K$ and $f$ is right $K'$-invariant, take $a=1$ to satisfy the subgroup condition of the previous result. Thus $\mathrm{classIntegral}_{\Gamma,K}f=[K:K']^{-1}\mathrm{classSum}_{\Gamma,K'}f$. [Lean source · Using identity translation to compute the integral on a finer level](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=160#L158)

### L165 classIntegral_sum

Suppose $F(g)=\sum_i L_i(f_i(ga_i))$ for additive $L_i$ and functions $f_i$ that are left $\Gamma$-invariant with open right stabilizers. Choose the common finer level

$$
K''=K\cap\bigcap_i a_i\bigl(K\cap\operatorname{Stab}_R(f_i)\bigr)a_i^{-1}.
$$

This is a finite intersection of open subgroups and every $f_i(\cdot a_i)$ is right $K''$-invariant. Compute the normalized class sum for $F$ at $K''$. Exchange the two finite sums and move the additive maps through the rational weights. An additive map between rational vector spaces commutes with rational scalar multiplication because division by a nonzero integer is unique. Apply the translated formula to each $f_i(\cdot a_i)$ to obtain $\int F=\sum_iL_i(\int f_i)$. [Lean source · Choosing a common open level and interchanging the finite sums](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=174#L162)

### L176 classIntegral_add

In the finite-sum formula use two functions, identity translations, and identity maps. This gives additivity of the class integral for smooth left-invariant functions. [Lean source · Applying the sum formula to two indices](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=178#L176)

### L180 map_classIntegral

In the same formula take a single index. If $F(g)=L(f(ga))$, we have $\mathrm{classIntegral}_{\Gamma,K}F=L(\mathrm{classIntegral}_{\Gamma,K}f)$. [Lean source · Restricting the sum formula to one term](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=182#L180)

### L188 smoothFunctions

In the right regular representation, take the functions with open right stabilizer. The zero function has this property. The intersection of the stabilizers of two functions fixes each of their linear combinations, so that combination has open right stabilizer. For the right translate $f(\cdot a)$, the open subgroup $a\operatorname{Stab}_R(f)a^{-1}$ fixes it. Thus these functions form a subrepresentation of the right regular representation. [Lean source · Checking closure under the zero element, linear combinations, and right translations](/?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean&view=source&end=191#L186)
