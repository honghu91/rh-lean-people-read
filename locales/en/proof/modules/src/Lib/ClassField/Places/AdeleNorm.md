# Ideal classes, unit ranks, and norms of finite ideles

Write $J_K=\mathbb A_{K,f}^\times$. Let $P_K$ be the subgroup of finite principal ideles and $U_S$ the subgroup of finite ideles that are integral units outside $S$. For $S=\varnothing$, write $U=U_\varnothing=\widehat{\mathcal O}_K^\times$. Normalize the local multiplicative valuation $v_w$ by $v_w(\varpi_w)=\exp(-1)$, where $\exp$ is the map from $\mathbb Z$ to the multiplicative value group. The additive order is $\operatorname{ord}_w(a)=-\log v_w(a)$. [Ideal exponents and local valuations](#l27-fractionalideal_count_ext "Starts at the first subsection for these definitions or lemmas")

## From finite ideles to ideal classes

### L27 fractionalIdeal_count_ext

A nonzero fractional ideal is uniquely a finitely supported product of integer powers of prime ideals. Two fractional ideals with the same exponent at every finite place have the same factorization and are equal. [Lean source · Prime factorization of fractional ideals](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=28#L27)

### L30 exists_idele_divisor_hom

For $a\in J_K$, define $d(a)=\prod_w\mathfrak p_w^{\operatorname{ord}_w(a_w)}$. Only finitely many components fail to be integral units, so this is a nonzero fractional ideal. Additivity $\operatorname{ord}_w(a_w b_w)=\operatorname{ord}_w(a_w)+\operatorname{ord}_w(b_w)$ and uniqueness of factorization give $d(ab)=d(a)d(b)$. The local condition $v_w(a_w)\le1$ is equivalent to $\operatorname{ord}_w(a_w)\ge0$. Also $d(a)=1$ means that all local orders vanish, or equivalently $a\in U$. If $a$ is the local uniformizer idele at $w$, then $d(a)=\mathfrak p_w$. [Lean source · Defining the fractional ideal and checking multiplication, integrality, and the kernel](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=38#L30)

For $x\in K^\times$ write $x=b/c$ with nonzero $b,c\in\mathcal O_K$. The exponent at $w$ of the principal fractional ideal $(x)=(b)(c)^{-1}$ is $\operatorname{ord}_w(b)-\operatorname{ord}_w(c)=\operatorname{ord}_w(x)$. Thus the divisor map $d$ sends the finite principal idele $x_f$ to $(x)$. [Lean source · Checking the principal ideal formula with integral numerator and denominator](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=45#L39)

[Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=45#L30)

### L47 exists_idele_classGroup_hom

Compose $d$ with the quotient map to the ideal class group to obtain $c:J_K\to\operatorname{Cl}(K)$. If $c(a)=1$, choose $x\in K^\times$ with $d(a)=(x)$. Then $d(a/x_f)=1$, giving $a/x_f\in U$. Conversely principal ideles map to principal ideals and $U$ maps to the unit ideal, giving $P_K U\subseteq\ker c$. Thus $\ker c=P_K U$. [Lean source · Computing the kernel of the map through fractional ideals](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=49#L47)

### L53 pow_classNumber_mem_principal_sup

If $h=|\operatorname{Cl}(K)|$, then every $a\in J_K$ satisfies $c(a^h)=c(a)^h=1$. The kernel formula gives $a^h\in P_K U$. [Lean source · The order of the class group annihilates every class](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=54#L51)

### L56 exists_valuation_eq_of_mem_sup

If $a\in P_K U_S$, write $a=x_f u$ with $x\in K^\times$ and $u\in U_S$. For each $w\notin S$ we have $v_w(u_w)=1$, hence $v_w(a_w)=v_w(x)$. [Lean source · Factoring into a principal idele and units outside the specified places](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=57#L56)

### L61 exists_sup_idelesUnitOff_eq_top

Let $R,R'$ be finite sets of places. For each class $\gamma$ in $c(J_K)$ choose a representative $a_\gamma\in J_K$. Valuations of nonzero local elements are locally constant. Requiring the same valuations as $a_\gamma$ at every place of the finite set $R'$ and excluding zero gives an open neighborhood of $a_\gamma$. By diagonal density choose $x_\gamma\in K^\times$ in it. Then $b_\gamma=a_\gamma/(x_\gamma)_f$ is an integral unit at every place of $R'$. [Density of the number field in the finite adeles](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l134-denserange_algebramap_finadele) · [Lean source · Using density to match finitely many valuations](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=66#L59)

Let $S$ be the union of $R$ with the sets of nonunit places of all $b_\gamma$. Each such set is finite and the class group is finite, so $S$ is finite. Also $S\cap R'\subseteq R$. For every $a\in J_K$ put $\gamma=c(a)$. Then $c(a/b_\gamma)=1$, giving $a/b_\gamma\in P_K U$. Since $b_\gamma\in U_S$ and $U\subseteq U_S$, we obtain $a\in P_K U_S$ and thus $P_K U_S=J_K$. [Lean source · Combining the supports of finitely many representatives](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=70#L67)

[Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=70#L61)

### L74 finiteIndex_idele_subgroup_of_isOpen

Let $H$ be an open subgroup of $J_K$ containing the finite principal ideles of all totally positive elements. Compute the index along the chain $H\subseteq H P_K\subseteq H P_K U\subseteq J_K$.

1. The group $(H P_K)/H$ is a quotient of $P_K$. The principal ideles of totally positive elements already lie in $H$, and total positivity is the kernel condition for the signs at all real embeddings. The sign group is finite, so this index is finite.
2. The group $(H P_K U)/(H P_K)$ is the quotient of the compact group $U$ by its open subgroup $U\cap H P_K$. It is compact and discrete, hence finite.
3. The group $J_K/(H P_K U)$ is a quotient of $J_K/(P_K U)$, which the kernel formula identifies with a subgroup of the finite ideal class group.

Indices multiply along the subgroup chain, so $H$ has finite index in $J_K$. [Lean source · Factoring the index using signs, compactness, and the class group](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=81#L72)

### L83 Open subgroup neighborhoods in the finite idele group

Every connected subset of the finite idele group projects to a connected subset of each local field, hence to a singleton. The coordinates determine the idele, so the group is totally disconnected. The compact open subgroup $U$ has an open-subgroup neighborhood basis at the identity because it is compact and totally disconnected. Since $U$ is open in $J_K$, the same subgroups form an identity neighborhood basis in $J_K$. [Lean source · The nonarchimedean group structure from the compact open unit group](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=87#L83)

## The $S$-unit theorem

### L91 exists_valuation_eq_exp_mul

Let $S$ be finite and fix $d:S\to\mathbb Z$. Take $a\in J_K$ with $a_w=\varpi_w^{-d(w)}$ for $w\in S$ and component $1$ elsewhere. Thus $v_w(a_w)=\exp(d(w))$ for $w\in S$. Let $h$ be the positive class number. The class-number power identity writes $a^h$ as $x_f u$ with $u\in U$. For $w\in S$ it follows that $v_w(x)=\exp(hd(w))$, while $v_w(x)=1$ outside $S$. Thus $x$ belongs to the group of units outside $S$, the $S$-unit group. [Lean source · Choosing the valuations of an idele and obtaining the S-unit by the class-number power](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=95#L89)

### L99 SUnit.dirichlet_unit_theorem

Write $\mathcal O_{K,S}^\times$ for the $S$-unit group. The map

$$
\lambda:\mathcal O_{K,S}^\times\longrightarrow\mathbb Z^S,\qquad
\lambda(x)=(\log v_w(x))_{w\in S}
$$

takes multiplication to addition. Its kernel consists of elements having valuation $1$ at every finite place, exactly $\mathcal O_K^\times$. The previous result gives $h\mathbb Z^S\subseteq\operatorname{im}\lambda\subseteq\mathbb Z^S$. The image is therefore finitely generated abelian of rank $|S|$. [Lean source · The valuation map, its kernel, and the rank of its image](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=112#L99)

Dirichlet's ordinary unit theorem makes $\mathcal O_K^\times$ finitely generated of rank $|\Phi_K|-1$, where $\Phi_K$ is the set of archimedean places. Lift finite generators of the image and combine them with generators of the kernel to generate the $S$-unit group. Tensor the short exact sequence with $\mathbb Q$ and add dimensions to get

$$
\operatorname{rank}_{\mathbb Z}\mathcal O_{K,S}^\times=|S|+|\Phi_K|-1 .
$$

[Mathlib source · Finite generation and rank of the ordinary unit group](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/NumberField/Units/DirichletTheorem.lean#L405-L426) · [Lean source · Combining finite generation and ranks of the kernel and image](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=112#L104)

## Norm maps and their local properties

### L114 The finite adelic algebra is free

Choose a field basis $(b_i)_i$ of $L/K$. The adelic basis lemma supplies a basis with the same index set over the finite adeles. Thus $\mathbb A_{L,f}$ is a free module over $\mathbb A_{K,f}$. [Adelic basis from a field basis](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean#l145-adelebasis) · [Lean source · Freeness from the basis](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source#L114)

### L116 The finite adelic algebra is a finite module

The extension $L/K$ has finite degree, so the field basis has a finite index set. The adelic basis obtained from it is also finite, giving finite generation of $\mathbb A_{L,f}$ over $\mathbb A_{K,f}$. [Lean source · Finite generation from the finite adelic basis](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source#L116)

### L122 continuous_adeleNorm

The finite adelic norm $\mathcal N(z)$ is the determinant of multiplication $y\mapsto zy$. The coordinate map for the adelic basis is a homeomorphism. The matrix entries depend continuously on $z$ because each column consists of the coordinates of a fixed basis element multiplied by $z$. The determinant is a finite polynomial in the entries, so $\mathcal N$ is continuous. [Coordinate homeomorphism for an adelic basis](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean#l127-ishomeomorph_adelecombination) · [Lean source · Continuity from the determinant of the multiplication matrix](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=124#L118)

### L126 adeleNorm_algebraMap

For $x\in L$, multiplication by $x$ in the field basis is a matrix over $K$. On the finite adeles, multiplication by the diagonal image of $x$ has a matrix in the corresponding adelic basis obtained by sending the same entries to $\mathbb A_{K,f}$. Determinants commute with this embedding, so $\mathcal N(x)$ is the diagonal image of the field norm $N_{L/K}(x)$. [Lean source · Comparing multiplication matrices and determinants in the two bases](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=129#L126)

### L131 adeleNorm_finAdeleIncl

On the diagonal image of $a\in K$, the multiplication operator is scalar with matrix $aI$, giving $\mathcal N(a)=a^{[L:K]}$. Both sides are continuous functions from $\mathbb A_{K,f}$ to itself and the image of $K$ is dense. The target is Hausdorff, so the equality holds for every $a\in\mathbb A_{K,f}$. [Lean source · Extending the scalar norm identity by density](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=132#L131)

### L134 finAdeleIncl_adeleNorm

Suppose $L/K$ is finite Galois. On the field $L$, the image of the norm is $\prod_{\sigma\in\operatorname{Gal}(L/K)}\sigma(y)$. Both sides extend continuously to finite adeles. One is the adelic norm followed by inclusion, and the other the finite product of the extensions of the Galois automorphisms. They agree on the dense image of $L$, so they agree throughout $\mathbb A_{L,f}$. [Lean source · Extending the Galois norm product to the finite adeles](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=136#L134)

### L145 adeleNorm_mem_Ohat

The field norm sends $\mathcal O_L$ to $\mathcal O_K$. The diagonal image of $\mathcal O_L$ is dense in $\widehat{\mathcal O}_L$, and $\widehat{\mathcal O}_K$ is compact and hence closed in the Hausdorff ring of finite adeles. Continuity of the adelic norm gives $\mathcal N(\widehat{\mathcal O}_L)\subseteq\widehat{\mathcal O}_K$. [Density of algebraic integers in the integral finite adeles](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l129-dense_%C3%B4) · [Lean source · Preserving integrality by density and closedness](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=147#L145)

### L151 adeleNorm_locIdele

Let $z$ be a local idele of $L$, with the given value at $w$ and component $1$ elsewhere. Let $v_0$ be the place below $w$. The $v_0$ component of $\mathcal N(z)$ is the local norm by definition. For $v\ne v_0$, take the idempotent $e_v$ in $\mathbb A_{K,f}$ that is $1$ at $v$ and $0$ elsewhere. Its image $e'_v$ in $\mathbb A_{L,f}$ is supported on places above $v$, so $e'_v z=e'_v$. The scalar norm gives $\mathcal N(e'_v)=e_v^{[L:K]}=e_v$. Multiplicativity gives $e_v\mathcal N(z)=e_v$, and the $v$ component gives $\mathcal N(z)_v=1$. Thus the norm is a local idele at $v_0$, with component $1$ at every other place. [Lean source · Testing the other components by place idempotents](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=155#L140)

### L157 v_adeleNorm_eq_one

If $y$ is an integral unit at every finite place, $y$ and $y^{-1}$ are integral adeles. The integrality of the norm sends both to integral adeles, and the images of $y$ and its inverse are inverse by multiplicativity. Thus $\mathcal N(y)$ is an integral unit and has local valuation $1$ everywhere. [Lean source · Applying integrality to both the idele and its inverse](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=159#L157)

### L163 adeleNorm_star

Assume $L,K$ are CM fields. Conjugation commutes with the inclusion of $K$ into $L$ and hence with the inclusion on finite adeles. If multiplication by $z$ has matrix $M$ in basis $(b_i)_i$, then multiplication by $\bar z$ has matrix $\bar M$ in basis $(\bar b_i)_i$. This follows by conjugating $z b_j=\sum_i M_{ij}b_i$. Taking determinants gives $\mathcal N(\bar z)=\overline{\mathcal N(z)}$. [Lean source · Conjugating both adelic algebras](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=164#L161)

### L166 units_map_adeleNorm_star

The multiplicative norm sends units to units. Apply $\mathcal N(\bar z)=\overline{\mathcal N(z)}$ to the underlying adele of a unit. Units are determined by their underlying elements, so the equality holds in the unit group too. [Lean source · Lifting commutation with conjugation to the units](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=167#L166)

## Construction of the adelic and local norms

### L120 adeleNorm

Use the finite free algebra $\mathbb A_{L,f}$ over $\mathbb A_{K',f}$ to define its norm as the determinant of multiplication. Multiplication operators compose on products, and determinants are multiplicative. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source#L120)

### L142 localNorm

Embed an element of $L_w^\times$ in the finite ideles with the specified component at $w$ and identity elsewhere. Apply the adelic norm and take the component below $w$. All three maps are multiplicative homomorphisms. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean&view=source&end=143#L142)
