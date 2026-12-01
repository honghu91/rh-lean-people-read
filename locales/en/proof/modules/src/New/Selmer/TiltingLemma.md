# Shortening Selmer modules by linear relations at auxiliary places

### L18 evalConjPair

For a group element $g$, send a cocycle function $c$ to the pair $(c(g),c((g^c)^{-1}))$. Both components are linear evaluations. [Lean source · Paired evaluation](/?file=src%2FNew%2FSelmer%2FTiltingLemma.lean&view=source&end=19#L17)

### L21 mem_selmerZ1_of_mem_selmerModule

Regard a Selmer cocycle defined by global relations as a cocycle with local conditions. It is continuous and satisfies the cocycle identity. Since the allowed ramification set is contained in $P\cup Q$, it is unramified outside that union. At each specified local decomposition group its restriction comes from the same global cocycle, which obeys the smaller relation set $K\subseteq L$. The field is totally imaginary, so there are no real-place conditions. [Lean source · Verifying the local Selmer conditions](/?file=src%2FNew%2FSelmer%2FTiltingLemma.lean&view=source&end=25#L21)

### L33 IsPencil.char_tame_gen

The character $h_w$ takes additive value $1$ on the tame generator at $w$. If $w\ne v$, the auxiliary-place conditions put both $v$ and $\bar v$ outside its ramification modulus, so $h_w(\gamma_v)$ has the trivial value. [Lean source · Inertia evaluations of the auxiliary characters](/?file=src%2FNew%2FSelmer%2FTiltingLemma.lean&view=source&end=35#L33)

### L40 IsPencil.pointChar_idOrConjInv

Form $\chi=\prod_w y_w^{h_w}$ from the characters $h_w$. At $\gamma_v$ only the factor at $v$ contributes, giving $\chi(\gamma_v)=y_v$. At $\phi_v$ with $v\ne P_0$, only the distinguished auxiliary place contributes, giving $y_{P_0}$. Anticyclotomic characters invert under conjugation, so evaluating at the conjugate inverse gives the same values. [Lean source · Evaluation at tame generators, Frobenii, and conjugate inverses](/?file=src%2FNew%2FSelmer%2FTiltingLemma.lean&view=source&end=44#L37)

### L50 IsPencil.length_le_of_drop_ties

Suppose $u^{\ell^k}=1$. Use line parameters $y_v=1+t_{v,i}(u-1)$ and parameter $u$ at the distinguished place. Since $k+2M\le N$, these parameters are $\ell^N$-th roots of unity modulo $\ell^M$ and define the twisted representation $R$. The extra length from removing a tie is the relative length of the relaxed module and the submodule obeying the tie. It equals the image length of $c\mapsto c(\gamma_v)-t_{v,i}c(\phi_v)$ on the relaxed module. Use the same comparison for the conjugate inverse. With several ties, the total cost is at most the sum of these lengths. [Root-of-unity property of the reduced line parameters](/proof/notes?file=src%2FNew%2FSelmer%2FLinePointPowers.lean#l88-dvd_one_add_mul_pow_sub_one) · [Lean source · Reducing the length increase to the individual ties](/?file=src%2FNew%2FSelmer%2FTiltingLemma.lean&view=source&end=74#L46)

The base representation is unramified at a new place, so $R(\gamma_v)=y_v I$. The norm is $1$ modulo $\ell^N$, and the truncation and twist orders meet the divisibility conditions for the tame affine action lemma. Hence the affine actions of Frobenius and the inertia generator commute. Compare their two compositions at the origin to obtain

$$
(R(\phi_v)-1)c(\gamma_v)=(y_v-1)c(\phi_v).
$$

At an ordinary auxiliary place with $t_{v,i}\ne0$, the pencil condition makes the base representation of $\phi_v$ the identity modulo $\ell^M$, so $R(\phi_v)=u I$. Since $y_v-1=t_{v,i}(u-1)$, the identity above shows that $R(\phi_v)-1$ kills the tie difference. If $t_{v,i}=0$, its right side vanishes directly. When the tie at the distinguished auxiliary place is removed, the hypothesis $u=1$ makes every twist parameter equal to $1$, giving the same kernel condition. The argument also applies on the conjugate inverse side. Replace Frobenius by the prescribed $w$ with the same reduction. The length of the multiplication kernel is at most $v(\det(u\rho(w)-1))$. Sum over the ties removed. [Tame affine action](/proof/notes?file=src%2FLib%2FClassField%2FGaloisCohomology%2FTameCocycles.lean#l44-tame_affineaction) · [A determinant bounds the length of the reduced kernel](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean#l136-length_ker_le_addval_det) · [Lean source · Commuting affine actions and comparing kernel lengths](/?file=src%2FNew%2FSelmer%2FTiltingLemma.lean&view=source&end=87#L75)

[Lean source](/?file=src%2FNew%2FSelmer%2FTiltingLemma.lean&view=source&end=87#L50)

### L94 IsPencil.length_le_of_unseen_class

Let $X(J)$ be the tied Selmer module modulo $a\mid\ell^M$, including vanishing at the chosen scalar inertia element. Suppose it contains a cocycle $y$ with a unit entry. At every admissible added place, assume the old paired Frobenius evaluations lie in the image of paired inertia evaluations after allowing ramification at the added place and its conjugate. The claim is that the old module has length at most the balanced budget $\beta$. [Lean source · Statement of the length bound](/?file=src%2FNew%2FSelmer%2FTiltingLemma.lean&view=source&end=99#L89)

Let $U$ be the intersection of the kernel of the representation modulo $\ell^M$ and the kernel of the cyclotomic character modulo $\ell^{M+1}$. Take the commutator with the full group of the normal subgroup generated by $\gamma$ and its conjugate inverse. Intersect with $U$ and impose the conjugation condition to obtain the normal subgroup $H$ used in counting. The tame generator $z$ at the distinguished auxiliary place and its conjugate belong to $U$. Integral coboundaries obey the original relations and old ties, since inertia at the added places acts trivially, and a nonzero slope forces the corresponding Frobenius to act trivially modulo the truncation. The split-prime relation theorem supplies the dual Selmer relations, their extensions to $U$, and the cardinality inequality relating their count to local lengths. [Selmer relation theorem for split primes](/proof/notes?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSelmerRelations.lean#l56-selmerz1exists_split_primes_relations) · [Lean source · The subgroups and dual relations](/?file=src%2FNew%2FSelmer%2FTiltingLemma.lean&view=source&end=134#L100)

Check the conjugation identity required by the counting lemma. For each $zh\in zH$, choose a new auxiliary prime with Frobenius close to $zh$, preserving the character and conjugate evaluations and avoiding the exceptional places of the relation theorem. By hypothesis there is a relaxed cocycle whose paired inertia values equal the paired Frobenius values of $y$. The tame generator used in reciprocity may differ from the given one. A common integer multiple matches the evaluations at the place and its conjugate. Insert that cocycle into the reciprocity sum for the pair of places. This yields the equality between the pairings with $y$ for the dual relation at $zh$ and $(zh)^c$, as required on the coset. [Lean source · Selecting a new place and applying reciprocity](/?file=src%2FNew%2FSelmer%2FTiltingLemma.lean&view=source&end=198#L168) · [Conjugate-pair count for the dual homomorphisms](/proof/notes?file=src%2FNew%2FSelmer%2FLinePointPowers.lean#l19-card_le_torsion_of_isotropic)

The count of dual relations is therefore at most the size of the submodule killed by $\alpha-\chi(g^c)\alpha'$. Convert the cardinality bound into a length bound. Evaluation at $\gamma$ is surjective on coboundaries, since $s-1$ is a unit, so subtracting the length of this image leaves the module vanishing at $\gamma$. At an old auxiliary place a tie determines inertia from Frobenius, and a local cocycle with both values zero vanishes. The local length there is thus bounded by the length of one coefficient module. Cancelling these contributions leaves precisely the local and scalar-difference budget in the balance condition. Hence $\operatorname{length}X(J)\le\beta$. [Lean source · From the relation count to the balanced budget](/?file=src%2FNew%2FSelmer%2FTiltingLemma.lean&view=source&end=167#L135)

[Lean source](/?file=src%2FNew%2FSelmer%2FTiltingLemma.lean&view=source&end=198#L94)

### L206 tilting

Let $O$ be a discrete valuation ring with Artinian quotient module $O/I$. Take $O$-linear maps $\Phi_0,\Phi_1:B\to(O/I)^m$ and a submodule $Y$. Let $Z$ be the sum of $Y\cap\ker(s\Phi_0-\Phi_1)$ over $s$. On each summand $\Phi_1=s\Phi_0$, so $\Phi_1 Z\subseteq\Phi_0 Z$. Pull $\Phi_0 Z$ back to a submodule $D$ of $O^m$. The submodule is finite free of rank at most $m$. By projectivity, lift reduction $D\to\Phi_0 Z$ to a map $\sigma:D\to Z$, then lift $\Phi_1\sigma$ through the same reduction to an endomorphism $T$ of $D$. [Lean source · Lifting both maps through a free module](/?file=src%2FNew%2FSelmer%2FTiltingLemma.lean&view=source&end=217#L204)

The residual characteristic polynomial of $T$ has at most $m$ roots. If the residue of $s$ avoids them, $s-T$ is invertible. For any element of $\Phi_0 Z$, lift it to $D$, apply $(s-T)^{-1}$, and then apply $\sigma$. This represents the original element as a value of $(s\Phi_0-\Phi_1)$ on $Z$. Its image therefore has length at least that of $\Phi_0 Z$. Comparing relative lengths of the kernels in that sum bounds the length of $Y\cap\ker(s\Phi_0-\Phi_1)$ by that of $Z\cap\ker\Phi_0$. The latter is contained in $Y\cap\ker\Phi_0\cap\Phi_1^{-1}(\Phi_0Y)$, giving the claim. [Lean source · Avoiding the residual roots and comparing lengths](/?file=src%2FNew%2FSelmer%2FTiltingLemma.lean&view=source&end=224#L218)

[Lean source](/?file=src%2FNew%2FSelmer%2FTiltingLemma.lean&view=source&end=224#L206)
