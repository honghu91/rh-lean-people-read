# Counting conjugation-invariant pairings and bounding twisted Selmer lengths

### L19 card_le_torsion_of_isotropic

Let $A=(O/I)^n$. Assume that $\rho(G)$ spans all matrices, that $U$ acts trivially on $A$, and that the normal subgroup $H\subseteq U$ is stable under the involution $c$ and contains all $[g,\gamma]$. Assume $z,z^c\in U$. The cocycle $y$ has a unit coordinate $y(g_0)_i$. Both $\gamma$ and $(\gamma^c)^{-1}$ act by the scalar $s$, both $s-1,s+1$ are units, and $\chi(\gamma)=\chi(\gamma^c)=1$ and $y(\gamma)=0$. Take $\tau=[g_0,\gamma]\in H$. Since $\rho(\tau)$ acts trivially on $A$, the cocycle identity gives $y(\tau)=(1-s)y(g_0)$, whose $i$-th coordinate is still a unit. Matrix units in the $i$-th column send that coordinate to any specified coordinate. The spanning hypothesis on $\rho(G)$ then shows that the vectors $\rho(k)y(\tau)$ span $A$ as $k$ varies. [Lean source · A commutator with a unit coordinate](/?file=src%2FNew%2FSelmer%2FLinePointPowers.lean&view=source&end=32#L14)

Fix $w,k$. Let $D(b,a)$ be the difference of the two sides of the pairing relation at $zb$ minus that difference at $zb(k\tau k^{-1})$, using scalar $a$ at both points. Conjugation invariance on $zH$ gives $D(b,a)=0$. Use triviality of the representation on $H$, the conjugation rule for $x_w$, and the cocycle identity for $y$ to expand $D(b\gamma b\gamma^{-1},rs)-D(b,rs(s+1))+D(1,rs^2)$. The constant terms, the terms involving $x_w(k\tau k^{-1})$, and the terms involving $x_w(b^c)$ cancel. The two remaining terms have the common scalar $r(s-1)(s+1)$, which ranges over $O$ as $r$ varies. Thus for $b\in H$ and arbitrary $t,k$,

$$
x_w(b)\bigl(t\,\rho(k)y(\tau)\bigr)
=x_w(\tau^c)\bigl(\chi(k^c)t\,\rho(k^c)^{-1}y(b^c)\bigr).
$$

Because the vectors $\rho(k)y(\tau)$ span $A$, the functional $x_w(\tau^c)$ determines $x_w$ on $H$. For $g\in U$, apply the conjugation rule to $g=[g,\gamma](\gamma g\gamma^{-1})$ to obtain $x_w(g)((s-1)m)=x_w([g,\gamma])(sm)$. Since $s-1$ is a unit and the commutator lies in $H$, this determines $x_w$ on $U$. The hypothesis that restriction to $U$ distinguishes the indices now gives injectivity of $w\mapsto x_w(\tau^c)$. [Lean source · The pairing identity and injectivity](/?file=src%2FNew%2FSelmer%2FLinePointPowers.lean&view=source&end=53#L33)

Take $b=\tau^c$ in the identity, and compare $k$ with $kg$, where $\rho(g)=\alpha I$ and $\rho((g^c)^{-1})=\alpha'I$. Subtracting the resulting identities shows that $x_w(\tau^c)$ kills all matrix translates of $y(\tau)$ multiplied by $(\alpha-\chi(g^c)\alpha')$. It therefore factors through the cokernel of multiplication by this scalar. A finite abelian group has the same cardinality as its dual, and an endomorphism of a finite module has kernel and cokernel of equal cardinality. Thus $|W|$ is at most the number of elements in $(O/I)^n$ killed by $\alpha-\chi(g^c)\alpha'$. [Lean source · Scalar torsion and the cardinality bound](/?file=src%2FNew%2FSelmer%2FLinePointPowers.lean&view=source&end=53#L42)

[Lean source](/?file=src%2FNew%2FSelmer%2FLinePointPowers.lean&view=source&end=53#L19)

### L64 exists_sharp_fitting_poly

Fix the point $y_0$ at which the bound is to be attained. Local constancy of the original representation modulo $\ell^M$ and of all the twisting exponents gives a common identity neighborhood on which the specialized representation acts trivially modulo $\ell^M$. The finite-coordinate theorem identifies the Selmer module with coordinate vectors annihilated by a relation module $R$, and $R$ contains $\ell^M$ times the entire coordinate module. Specialize $R$ at $y_0$. Over the discrete valuation ring, choose a square matrix with rows in the specialized relation module and a submodule whose annihilator is precisely that relation module, with determinant valuation at most the length of this submodule. Since the submodule is contained in the Selmer coordinate module at $y_0$, the determinant valuation is at most the Selmer length there. Lift the rows to polynomial relations and take the determinant of the lifted matrix as $F$. [Finite-coordinate theorem for Selmer modules](/proof/notes?file=src%2FNew%2FSelmer%2FCorepresentable.lean#l267-exists_corepresenting_coords) · [Choosing a square matrix of relations](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean#l160-exists_matrix_addval_det_le_length) · [Lean source · The finite presentation and its determinant](/?file=src%2FNew%2FSelmer%2FLinePointPowers.lean&view=source&end=82#L61)

In any target discrete valuation ring and at any point $y$, these rows remain valid relations. The Selmer coordinate module therefore embeds in the kernel of their matrix modulo $\ell^M$. The kernel length is at most $v(F(y))$. At $y_0$ this inequality combines with the reverse inequality to give equality. [Determinant bound for the kernel length](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean#l136-length_ker_le_addval_det) · [Lean source · The determinant bound at every point](/?file=src%2FNew%2FSelmer%2FLinePointPowers.lean&view=source&end=86#L80)

[Lean source](/?file=src%2FNew%2FSelmer%2FLinePointPowers.lean&view=source&end=86#L64)

### L88 dvd_one_add_mul_pow_sub_one

Assume $u^{\ell^k}=1$ and put $v=1+t(u-1)$. Modulo $\ell$, raising to the $\ell^k$-th power is an iterate of Frobenius. Hence $(u-1)^{\ell^k}\equiv0$ and $(v-1)^{\ell^k}$ is also divisible by $\ell$. Frobenius then gives $v^{\ell^k}-1\in \ell O$. If $b-1$ is divisible by a positive power of $\ell$, the binomial expansion of $b^\ell-1$ increases that divisibility by at least one power of $\ell$. Iterating up to $N\ge k+M$ gives $\ell^M\mid v^{\ell^N}-1$. [Lean source](/?file=src%2FNew%2FSelmer%2FLinePointPowers.lean&view=source&end=95#L88)
