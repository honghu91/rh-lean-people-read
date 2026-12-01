# Transfer and a first-order operator at one auxiliary prime

### L15 exists_line_stabilizer_log

Let $q$ be the residue-field size, assume $m\mid q-1$, and choose a unit $u$ whose reduction generates $\mathbb F_q^\times$. In $\Gamma=\mathrm{GL}_N(\mathbb F_q)$ take the stabilizer $H$ of the first coordinate line. For $h\in H$, the first diagonal entry is the scalar by which it acts on that line, so these entries multiply under composition. Taking the discrete logarithm of the scalar modulo $m$ gives $a:H\to\mathbb Z/m\mathbb Z$ sending the reduced generator to $1$. The preimage of the stabilizer under local reduction is the corresponding block parahoric. [Lean source · Construction of the line character](/?file=src%2FNew%2FPatching%2FOnePrime.lean&view=source&end=32#L11)

For the transfer character $\operatorname{Ver}(a)$, let $d(z)$ be its value at $\operatorname{diag}(z,1,\ldots,1)$. Permutation conjugation moves any diagonal coordinate to the first, so on diagonal matrices the transfer is $d(\det g)$. The additive parameter group of elementary transvections has order a power of the residue characteristic, prime to $m$, so the transfer vanishes on transvections. Diagonal matrices and transvections generate $\Gamma$, proving determinant factorization. The pro-Iwahori reduces to triangular unipotent matrices, whose first diagonal entry and determinant are both $1$, so both characters are trivial there. [Lean source · Determinant factorization and the local preimage](/?file=src%2FNew%2FPatching%2FOnePrime.lean&view=source&end=46#L33)

Put $\gamma=\operatorname{diag}(\bar u,1,\ldots,1)$. On the central scalar $\bar u I$, the transfer is $N\,d(\bar u)$ in additive notation. Each coset contributes the same value $1$ to the transfer, so it is also $[\Gamma:H]=1+q+\cdots+q^{N-1}$. Modulo $m$ we have $q=1$, giving $N\,d(\bar u)=N$. Multiply by $(N-1)!$ to get $N!\operatorname{Ver}(a)(\gamma)=N!$. [Lean source · Transfer of the central scalar and the coset count](/?file=src%2FNew%2FPatching%2FOnePrime.lean&view=source&end=50#L47)

[Lean source](/?file=src%2FNew%2FPatching%2FOnePrime.lean&view=source&end=50#L15)

### L61 weightedSum

Let $\rho$ be an action of the finite group and $c:\Gamma\to\mathbb Z/m\mathbb Z$ a character in additive notation. For an integer-valued function $f$, set $W_c(f)=\sum_{g\in\Gamma} f(c(g))\rho(g)$. Integer weights act by the additive structure of the ring, so termwise addition gives $W_c(f+f')=W_c(f)+W_c(f')$. [Lean source · The character-weighted group sum](/?file=src%2FNew%2FPatching%2FOnePrime.lean&view=source&end=61#L59)

### L64 mul_weightedSum

Multiply the sum on the left by $\rho(g)$ and reindex by $h'=gh$. Then $c(h)=c(h')-c(g)$, giving $\rho(g)W_c(f)=W_c(f(\,\cdot-c(g)))$. [Lean source · Reindexing the finite sum by left multiplication](/?file=src%2FNew%2FPatching%2FOnePrime.lean&view=source&end=65#L63)

### L72 map_eq_of_weights_modEq

If the integral weights $f,g$ are pointwise congruent modulo $m$, there is an integer-valued function $h$ with $f-g=mh$. Apply the additive map $B$ and then the ring homomorphism $\sigma$ into a ring with $m=0$. This gives $\sigma(Bf)-\sigma(Bg)=m\sigma(Bh)=0$. [Lean source · Pointwise witnesses of divisibility for the differences](/?file=src%2FNew%2FPatching%2FOnePrime.lean&view=source&end=74#L70)

### L81 one_prime_first_order

Let $H$ be a subgroup of the finite group $\Gamma$, with full group sum $\mathcal N=\sum_g\rho(g)$. Write $r_\eta$ for a representative of $\eta\in\Gamma/H$, and put $T=\sum_\eta\rho(r_\eta)$ and $U=\sum_\eta\rho(r_\eta^{-1})$. For $x,g\in\Gamma$, decompose $gx=r_{gxH}w(g,x)$ with $w(g,x)\in H$. For an integer weight $f$ on $H$, the bijection $(\eta,p)\mapsto r_\eta p x^{-1}$ gives

$$
T\!\left(\sum_{p\in H}f(p)\rho(p)\right)\!\rho(x^{-1})
=\sum_{g\in\Gamma}f(w(g,x))\rho(g).
$$

Let $a$ be an additive character of $H$ modulo $m$, and $\sigma$ a ring homomorphism killing $m$. Assume the additive map $B$ from integer weights to operators satisfies $B(f)\rho(p)=B(f(\,\cdot-a(p)))$. Let $v$ choose integer representatives of classes modulo $m$. Form $F=T B(-v)U$. The given subring contains the group action and the image of $B$, hence contains $F$, and its elements commute with $\operatorname{ac}(t)$. [Lean source · Coset decomposition and choice of the first-order operator](/?file=src%2FNew%2FPatching%2FOnePrime.lean&view=source&end=100#L90)

**Remainder from the group action.** Assume $\sum_{p\in H}\rho(p^{-1})\Psi\rho(p)=n$ and that left multiplication by $H$ fixes $B(1)$. The coset decomposition gives $\mathcal N\Psi B(1)=n\,T B(1)$. Assume $L B(1)=0$ and $L\rho(g)=L$. Multiplying the group-sum identity by $L$ on the left gives zero on the right and $|\Gamma|L\Psi B(1)$ on the left. Cancel $|\Gamma|$ to obtain $L\Psi B(1)=0$. Reindex $U\rho(g)$ by the permutation of $\Gamma/H$ from $g$. The identity $r_{gr_\eta H}^{-1}g=w(g,r_\eta)r_\eta^{-1}$ and the right-multiplication rule make the weight difference in $F(\rho(g)-1)$ congruent modulo $m$ to the constant $v(a(w(g,r_\eta)))$. Multiply by $n$, use the group-sum identity, and apply $\sigma$ to obtain $\sigma(\mathcal N Z_g)$, where [Congruent weights have the same image modulo $m$](/proof/notes?file=src%2FNew%2FPatching%2FOnePrime.lean#l72-map_eq_of_weights_modeq)

$$
Z_g=\Psi B(1)\sum_\eta v(a(w(g,r_\eta)))\rho(r_\eta^{-1}).
$$

The relation just proved gives $LZ_g=0$. [Lean source · Remainder formula and its annihilation](/?file=src%2FNew%2FPatching%2FOnePrime.lean&view=source&end=107#L98)

**The two weighted identities.** Weight $H$ by $a$ and multiply on each side by the coset sums. Modulo $m$ this gives the full group sum weighted by $\operatorname{Ver}(a)$, since the coefficient of each $g$ is the transfer sum $\sum_\eta a(w(g,r_\eta))$. Use the quadratic integer weight $f(x)=-v(x)(v(x)+k)$, giving $f(x-k)-f(x)\equiv2kx\pmod m$. The first assumed identity replaces $B$ acting with this weight difference on $\operatorname{ac}(t)$ by the subgroup weighted sum acting on $\operatorname{ac}(t')$. Multiply by the coset sums on both sides and apply $\sigma$. Since $\operatorname{ac}(t),\operatorname{ac}(t')$ commute with $U$, this gives

$$
2k\,\sigma(F\,\operatorname{ac}(t))
=-\sigma(W_{\operatorname{Ver}(a)}(2kv)\operatorname{ac}(t')).
$$

The second identity replaces the right side by $-\sigma((\rho(\gamma)-1)W_{\operatorname{Ver}(a)}(2kv)r)$. Left multiplication by $\rho(\gamma)$ shifts the weight by $-\operatorname{Ver}(a)(\gamma)$, so the difference of weights is the constant $-2k\operatorname{Ver}(a)(\gamma)$. Insert $k\operatorname{Ver}(a)(\gamma)=k$ and the outside minus sign to get $2k\,\sigma(\mathcal N r)$. [Lean source · Transfer and the first difference of a quadratic weight](/?file=src%2FNew%2FPatching%2FOnePrime.lean&view=source&end=118#L108)

[Lean source](/?file=src%2FNew%2FPatching%2FOnePrime.lean&view=source&end=118#L81)
