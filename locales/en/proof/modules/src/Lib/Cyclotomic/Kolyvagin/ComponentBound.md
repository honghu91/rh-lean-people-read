# Kolyvagin cocycles, Artin reciprocity, and bounds on cyclotomic components

We use additive notation for multiplication in $\Omega^\times$, with $g u$ for the Galois action, $k u$ for exponentiation, and $u^\times$ for the corresponding field element in multiplicative notation. The valuation $B$ is multiplicative, and principal units satisfy $B(u^\times-1)<1$.

### L29 IsFrob.sub_nsmul_mem_principalUnits

Write $v$ for the nonzero field element corresponding to $u$. By $B(v)^m=1$ and $m>0$, $B(v)=1$. The Frobenius condition gives $B(gv-v^a)<1$ and $B(v^a)=1$. Divide the difference by $v^a$ to get $B(gv/v^a-1)<1$, the principal-unit condition. [Lean source](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=31#L29)

### L33 eq_of_mem_principalUnits

Write $u=\mu_m(a-b)$, where $\mu_m$ identifies $\mathbb Z/m\mathbb Z$ with the group of $m$-th roots of unity. Then $u^m=1$ and $B(u-1)<1$. By $B(m)=1$ reduction on the $m$-th roots is injective, by `eq_of_val_sub_lt_one`, so $u=1$. Injectivity of $\mu_m$ gives $a=b$. [Lean source](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=35#L33)

### L39 mem_cycloGalGroup_of_inertia

Take an $N$-th root of unity $z$. By $N=ma$, $z^a$ is an $m$-th root, so $g(z^a)=z^a$, and $B(z^a)=1$. Since $g$ is in inertia and $B(a)=1$, apply `inertia_fixes_root_of_unit` to the $a$-th root to obtain $g(z)=z$. Therefore $g$ lies in the mod-$N$ cyclotomic kernel. [Lean source](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=42#L39) · [Inertia acting on roots of units](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FTameInertia.lean#l25-inertia_fixes_root_of_unit)

### L44 exists_inertia_cycChar_eq

By `exists_comap_intQpBar_eq` choose an embedding $\Omega\hookrightarrow\overline{\mathbb Q}_\ell$ making $B$ the pullback of the local integer valuation. The lemma `exists_galois_restrict` supplies the compatible restriction homomorphism. Since $a$ is prime to $\ell$, `exists_inertia_cyclotomicGp_eq` gives a local inertia element with cyclotomic character $a$. Its restriction is in inertia for $B$. Equivariance preserves the action on every root of $\ell$-power order, so its $\ell$-adic cyclotomic character is still $a$. [Lean source](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=47#L44) · [Local cyclotomic inertia lemma](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicRamification.lean#l25-exists_inertia_cyclotomicgp_eq)

### L49 cycPowDirichlet_smul

Set $k=v_\ell(m)$. Reduce the character value $a$ modulo $Nm$ to the moduli $\ell^k$ and $N$. The first congruence gives $\ell^k\mid\mathrm{cyc}_\ell(g)-a$ in $\mathbb Z_\ell$. As $m$ and $\ell^k$ are associates in $\mathbb Z_\ell$, $m$ divides the difference and hence the difference of the two $e$-th powers. Map into $O$ and multiply by $\psi(a)$ given by the congruence modulo $N$. The two actions on $x$ differ by the action of a multiple of $m$, which vanishes on $x$ by $mx=0$. [Lean source](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=55#L49)

### L64 exists_kolyvagin_cocycles

**Construction.** Set $d_0=N\ell^n$, $R=\mathbb Z/\ell^n\mathbb Z$, and $V=O/\ell^nO$, writing $[u]_r=u/r+\mathbb Z$ for the image of a residue class modulo $r$ in $\mathbb Q/\mathbb Z$. Choose $J$ by `exists_jacobi_family` and choose $y(x)$ with $\ell^n y(x)=J(x)$. For $q\in P$ the cyclic group $(\mathbb Z/q\mathbb Z)^\times$ has order $q-1$ divisible by $\ell^n$. Take the additive logarithm $L_q:(\mathbb Z/q\mathbb Z)^\times\to R$ sending its chosen generator to $1$. For $S\subseteq P$ and shifts $d_q\in R$ let $\Lambda_{S,d}$ first apply the following operators to an $R$-valued function $F$

$$
D_{q,d}F(x)=\sum_{u\in(\mathbb Z/q\mathbb Z)^\times}(L_q(u)-d_q)F(x+[u]_q),
$$

Then take $\sum_{a\in(\mathbb Z/d_0\mathbb Z)^\times} a^e\psi(a)F([a]_{d_0})$ in $V$. The translations commute, so one can expand them in any order. Fix $S\subseteq P$ and set $M=d_0\prod_{q\in S}q$. The sums involve only $M$-torsion points, and $p\equiv1\pmod M$. At those points $\gamma$ and $g\gamma g^{-1}$ act identically on $J(x)$ because the cyclotomic character modulo $M$ has abelian image. Therefore

$$
F_g(x)=\mu_{\ell^n}^{-1}\bigl(\gamma y(x)-(g\gamma g^{-1})y(x)\bigr)
$$

is defined at these points. Elsewhere the source uses an arbitrary extension of the inverse. Define $\kappa_S(g)=\Lambda_{S,0} F_g$. [The Jacobi family and its distribution relation](/proof/notes?file=src%2FLib%2FCyclotomic%2FStickelberger%2FGaussSums.lean#l96-exists_jacobi_family) · [Lean source · Definition](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=97#L71)

**Change of variables and shifts.** Suppose $G(x)=F(ax)$ on $M$-torsion points, with $a$ representing the cyclotomic character of $g$ modulo $d_0$, and with the residue of $a$ at every $q\in T\subseteq S$ a unit $v_q$. Then

$$
(\mathrm{cyc}_\ell^e\psi)(g)\,\Lambda_{T,d}G
=\Lambda_{T,f}F,\qquad f_q=d_q+L_q(v_q).
$$

For $T=\varnothing$, replace $u$ by $a u$ in the character sum and use L49 for the scalar $a^e\psi(a)$. To adjoin a prime $q$, replace $u$ by $v_q u$ in $D_{q,d}$. This gives $L_q(v_qu)-f_q=L_q(u)-d_q$ and $a(x+[u]_q)=ax+[v_qu]_q$, proving the induction step. With $g=1,a=1$, functions agreeing on $M$-torsion give equal values. If $r\in P\setminus T$, take $g=1,a=r$ because $r\equiv1\bmod d_0$ and the residue is a unit at every prime in $T$. Replacing $x\mapsto F(rx)$ by $F$ then only changes shifts.

For any $i$ and $r\in S$, apply the distribution relation of $J$ in $R$ to obtain

$$
\sum_{b\in\mathbb Z/r\mathbb Z}F_i(x+[b]_r)=F_i(rx) \qquad (Mx=0).
$$

The conditions $r\mid M$ and $r\equiv1\bmod c$ give the distribution relation. Thus the $\ell^n$-fold multiple of $U=\sum_b y(x+[b]_r)-y(rx)$ is torsion, so $U$ is torsion. The abelian cyclotomic image makes $\gamma$ and $i\gamma i^{-1}$ act identically on $U$. Use injectivity of $\mu_{\ell^n}$ for the resulting equality. Now induct on $T\subseteq S$, changing shifts one $r\in T$ at a time. The change is a scalar multiple of $\Lambda_{T\setminus\{r\},d}$ applied to $\sum_bF_i(x+[b]_r)-F_i(x)$. By the distribution identity the sum becomes $F_i(rx)$, and the variable change removes $r$. The induction hypothesis removes the resulting shifts on the smaller set. Thus $\Lambda_{T,d}F_i=\Lambda_{T,0}F_i$. [Lean source · Change of variables and independence of the shifts](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=120#L98)

**Cocycle and vanishing conditions.** For $g,i$ take a representative $a$ for the cyclotomic character of $g$ modulo $M$. Since $t=g y(x)-y(ax)$ is $\ell^n$-torsion, $g\gamma g^{-1}$ and $gi\gamma(gi)^{-1}$ act identically on $t$. Substitute $y(ax)=g y(x)-t$ into the two root-of-unity values in $F_{gi}(ax)-F_g(ax)$. Cancelling $t$ leaves $\mu_{\ell^n}(a F_i(x))$. Change of variables, independence of the shifts, and linearity now give
$\kappa_S(gi)=\kappa_S(g)+(\mathrm{cyc}_\ell^{e+1}\psi)(g)\kappa_S(i)$。
For each $x$ the orbit map of the Galois group on the discrete algebraic element $y(x)$ is locally constant. Only finitely many $M$-torsion points occur, so $\kappa_S$ is locally constant. At $i=\gamma$ the commutator difference is zero, so $\kappa_S(\gamma)=0$.

For the local vanishing calculation let $\tau$ be in inertia at $A$, fixing the $M$-th roots of unity. Take $a$ representing the cyclotomic character of $\gamma$ modulo $M$. Suppose $A(\ell^n)=1$ and that some $r$ satisfies

$$
\tau r-r=\mu_{\ell^n}(b),\qquad
A\big((\ell^n(y(x)-m_c(x)r))^\times\big)=1,\quad m_c=\mathrm{floorDiff}\ c,
$$

with the second equation for every $Mx=0$. Then $a m_c(x)b-F_\tau(x)=m_c(ax)b$ in $R$. Set $v_x=y(x)-m_c(x)r$. By L29, $(\tau-1)v_{ax}-a(\tau-1)v_x$ is a principal unit. Expand using that $\tau$ fixes $\gamma y(x)-y(ax)$, and that $\gamma$ and $\tau\gamma\tau^{-1}$ act by multiplication by $a$ on $\tau y(x)-y(x)$. The two quantities are killed by $\ell^n$ by equivariance of $J$ and the fact that $\tau$ fixes the $M$-th roots, respectively. The expansion gives $\mu_{\ell^n}(a m_c(x)b-F_\tau(x)-m_c(ax)b)$, and L33 gives the claimed equality.

If $A$ is outside $\ell,p,S$ and $\tau$ is an inertia element fixing the $N$-th roots of unity, then $A(M/N)=1$. By L39, $\tau$ fixes the $M$-th roots. The unit property of the Jacobi family permits $r=0,b=0$, so $F_\tau$ vanishes on all relevant torsion points. For $S=\varnothing$ and $A=B$, take an $\ell^n$-th root $r$ of the ground field uniformizer $\ell^n r$ and use `exists_isTameGeneratorFor` to choose $\tau$ with $b=1$. The congruence $p\equiv1\bmod d_0$ ensures $A(\ell^n)=1$ and that the decomposition group fixes the $d_0$-th roots. By $\operatorname{ord}_B(J(x))=m_c(x)$, subtracting $m_c(x)$ times the uniformizer gives valuation zero, the local unit condition. Hence $F_\tau(x)=a m_c(x)-m_c(ax)$. Set $W=\Lambda_{\varnothing,0}m_c$ and apply the change of variables to obtain
$(\mathrm{cyc}_\ell^e\psi)(\gamma)\kappa_\varnothing(\tau)=((\mathrm{cyc}_\ell^{e+1}\psi)(\gamma)-1)W$. If $\kappa_\varnothing$ vanishes on inertia at $B$, the right side also vanishes. [Lean source · Local computation and the cocycle identity](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=154#L121) · [Tame inertia generator](/proof/notes?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSelmerBasic.lean#l26-exists_istamegeneratorfor)

**Matching Frobenius with inertia.** Take $q\in P\setminus S$, a place $A$ above $q$, and a $q$-Frobenius $\varphi$. Choose $v\in(\mathbb Z/q\mathbb Z)^\times$ with $L_q(v)=1$. One has $(q,M)=1$ and $p\equiv1\bmod qM$. By L44 choose inertia $\tau$ with cyclotomic character $v^{-1}$ modulo $q$. By $A(M)=1$, $\tau$ fixes the $M$-th roots while $\varphi$ acts on them by the $q$-th power. For $Mx=0$ set $Y_b=y(x+[b]_q)$ and $y_*=y(qx)$, and choose an integer lift $\lambda_u$ of $L_q(u)$. The quantities $\tau Y_{vu}-Y_u$ and $\varphi Y_0-y_*$ are killed by $\ell^n$ by Jacobi equivariance modulo $qM$ and $M$, respectively. Also $Y_b^{\ell^n}$ is a unit at every place above $q$, and $\ell^n(Y_b-Y_0)$ is a principal unit there. This uses $p\ne q$ and the local Jacobi congruence.

Set

$$
W_\delta=\sum_{b\bmod q}Y_b-(\delta\varphi\delta^{-1})Y_0+
\sum_{u\bmod q}^{\times}\lambda_u\big((\delta\tau\delta^{-1})Y_{vu}-Y_u\big).
$$

The element $W_\delta$ is a principal unit at $\delta A$. Indeed, write $\tau'=\delta\tau\delta^{-1}$ and $\varphi'=\delta\varphi\delta^{-1}$. The substitution $u\mapsto vu$ rewrites the expression as

$$
\sum_u^\times\big[\lambda_u(\tau'Y_{vu}-Y_{vu})
-(\lambda_{vu}-\lambda_u-1)(Y_{vu}-Y_0)\big]
-(\varphi'Y_0-qY_0).
$$

The first and last terms are principal units by L29. The exponent difference $\lambda_{vu}-\lambda_u-1$ is divisible by $\ell^n$, so the middle term is also a principal unit. The distribution relation applies by $q\mid qM$ and $(q,c)=1$, making $\ell^n(\sum_bY_b-y_*)$ torsion. Together with the two $\ell^n$-torsion identities above, this makes $W_1$ torsion. Thus $\gamma W_1$ is an integer multiple of $W_1$ and still a principal unit at $A$. Also $\gamma W_{\gamma^{-1}}$ is transported back from $\gamma^{-1}A$ to $A$ and is a principal unit there.

Expand their difference. The action of $\gamma$ and of every conjugate of it on $\ell^n$-th roots of unity is the same, so the corrections $\tau Y_{vu}-Y_u$ and $\varphi Y_0-y_*$ cancel. Hence
$\mu_{\ell^n}\big(\sum_u^\times L_q(u)F_\tau(x+[u]_q)-F_\varphi(qx)\big)=\gamma W_1-\gamma W_{\gamma^{-1}}$。
By $A(\ell^n)=1$ and L33, the expression in parentheses is zero. Insert the identity into $\Lambda_{S\cup\{q\},0}$ and change variables by $q\equiv1\bmod d_0$ to remove the shift. This gives $\kappa_{S\cup\{q\}}(\tau)=\kappa_S(\varphi)$. [Lean source · Passing from Frobenius to inertia](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=186#L155)

[Lean source](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=186#L64)

### L196 cycPowDirichlet_smul_eq_self

If $g$ belongs to the cyclotomic kernel modulo $Nm$, both $g$ and $g^{-1}$ have character value $1$ modulo $Nm$. Use $a=1$ in L49 for $g$ and $g^{-1}$. Since $\psi(1)=1$, both scalars act as the identity on $y$. The inverse character evaluated at $g$ is the original character evaluated at $g^{-1}$. [Lean source](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=198#L196)

### L202 zeroSubgroup

The cocycle equation gives $z(1)=0$ and closure of the zero set under multiplication, with $z(g^{-1})=-\chi(g)^{-1}z(g)$ giving closure under inverses. Thus it is a subgroup. Local constancy in `vanishingCocycles` makes it open. [Lean source](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source#L202)

### L204 not_cycloGalGroup_le_zeroSubgroup

Suppose the cyclotomic kernel modulo $f$ lies in the zero subgroup of $z$. For any $g$, $(\gamma g)^{-1}g\gamma$ belongs to the kernel because the cyclotomic image is abelian, so $z((\gamma g)^{-1}g\gamma)=0$. Expanding the cocycle in the two orders and using `sah` gives $(\chi(\gamma)-1)z(g)=(\chi(g)-1)z(\gamma)=0$. Pointwise this is $(\chi(\gamma)-1)z=0$, a contradiction. [Lean source](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=206#L204) · [The commutator identity](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FDecompositionLocal.lean#l95-sah)

### L209 finite_vanishingCocycles

Give the finite module $M$ the discrete topology and the action defined by $\chi$. Each stabilizer contains the open cyclotomic kernel modulo $N\ell^n$, so the action is continuous. Let $S_0$ be the finite set of places above $N$ and $\ell$. At inertia outside $S_0$, the valuation of $N$ is $1$, so inertia fixes the $N$-th roots. The inertia also lies over a place outside $\ell$, hence is in $s$ by hypothesis. The cocycle vanishes there and is continuous by local constancy. It therefore lies in the finite set of cocycles given by `selmerZ1.finite_unramified_cocycles`. [Lean source](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=216#L209) · [Finiteness of unramified cocycles](/proof/notes?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSelmerBasic.lean#l58-selmerz1finite_unramified_cocycles)

### L220 exists_inertia_cycPowDirichlet_eq

At $B$ use L44 to take inertia $i$ with $\ell$-adic cyclotomic character $a$. By $a\equiv1\bmod N$, $i$ has character $1$ modulo the $\ell$-power part of $N$. Write $N=\ell^{v_\ell(N)}N'$, so $B(N')=1$. By L39, $i$ fixes all $N$-th roots, so the $\psi$ factor is $1$ and the resulting character is $a^e$. [Lean source](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=225#L220)

### L233 artin_law_component

Set $K=\mathbb Q(\mu_{Nm})$, $G=\operatorname{Gal}(\Omega/K)$, $\Upsilon=\mathrm{cyc}_\ell^e\psi$, and $d=2(a^e-1)$. By hypothesis $y$ is fixed by $G$ and is an element of $K^\times$. The congruence $q\equiv1\pmod{Nm}$ gives complete splitting of $q$ in $K$. For each unit $u$ modulo $Nm$, let $w_u$ be the restriction of $s(u)^{-1}B$ to $K$. These $w_u$ enumerate the places over $q$ exactly once. Indeed, equality would put the quotient of the two lifts modulo $G$ in the image of the decomposition group of $B$, which is trivial. Conversely all places over $q$ are Galois conjugates. The ramification index and residue degree are $1$, so valuation compatibility gives
$k_u:=\operatorname{ord}_{w_u}(y)=\operatorname{ord}_{B}(s(u)y)\in\mathbb Z$. [Lean source · Places above $q$ and their valuations](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=249#L239) · [Lean source · Enumerating the places](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=269#L263)

Test vanishing by all additive homomorphisms $\lambda:O/\ell^\nu O\to\mathbb Q/\mathbb Z$, which separate points. Define $\eta(g)=\lambda(d\,x(g))$ on $G$. By $m x=0$ and L196, $G$ acts trivially on the values of $x$. Thus $\eta$ is a continuous homomorphism with $m\eta=0$. For complex conjugation $c$ in $G$, $2x(c)=x(c^2)=0$, so $\eta(c)=0$.

At a place $A$ above $\ell$ choose inertia $\delta$ by L220 with $\Upsilon(\delta)=a^e$. For $g\in G$ in its decomposition group, $(\delta^{-1}g)^{-1}(g\delta^{-1})$ is in the same decomposition group and fixes the $N$-th roots since the cyclotomic image is abelian. By local vanishing for $\mathrm{component}$, $x$ vanishes on the commutator. Apply `sah` to $\delta^{-1},g$ to obtain
$(a^e-1)x(g)=(\Upsilon(g)^{-1}-1)x(\delta^{-1})=0$, where the last equality uses L196. Thus $\eta$ vanishes on the decomposition groups above $\ell$. Away from $\ell$, inertia in $G$ fixes the $N$-th roots. The other local vanishing condition on $x$ gives $\eta=0$ on that inertia. Thus $\eta$ is unramified at all finite places. [Lean source · Local vanishing of the global character](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=256#L248)

The finite Artin image of the principal idèle of $y$ is killed by $\eta$, since the infinite-place complex conjugations are killed as well. Away from $q$, a local Artin term is zero if $\eta$ kills the decomposition group there. Otherwise the hypothesis expresses $y$ as a unit times the $m$-th power of an inertia-fixed element. This term is also zero by the second local case in `sum_ord_smul_frob_eq_zero`, using $m\eta=0$. Thus
$\sum_u k_u\,\eta(s(u)^{-1}\varphi s(u))=0$。
Since $\varphi\in G$, its action on the values of $x$ is trivial. The cocycle conjugation formula and L49 give $x(s(u)^{-1}\varphi s(u))=u^e\psi(u)x(\varphi)$. Substitute into the sum and vary $\lambda$ to obtain $(\sum_u k_u u^e\psi(u))d\,x(\varphi)=0$. [Lean source · Artin summation and substitution](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=271#L257) · [Summation of local contributions](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FAvatars.lean#l83-sum_ord_smul_frob_eq_zero)

[Lean source](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=271#L233)

### L279 reciprocity_mod_ell

Set $z=\kappa(\tau)$ and $W=Oz$. The module $W$ is finite and killed by $\ell$. Choose an $\mathbb F_\ell$-basis $b_i$. Use $\mu_\ell$ on coordinate $i$ and extend it to an additive homomorphism $L_i:M\to\Omega^\times$, possible because the multiplicative group of an algebraically closed field is divisible. On $G=\operatorname{Gal}(\Omega/\mathbb Q(\mu_{N\ell}))$, the scalar action on $\kappa$ is trivial by L196, and $G$ fixes the $\ell$-th roots in the image. Local constancy of $\kappa$ makes $L_i\kappa|_G$ a continuous multiplicative cocycle. By `hilbert90_unitsRep` take $r_i$ with $L_i\kappa(g)=g r_i-r_i$ on $G$. Then $y_i=\ell r_i$ is fixed by $G$. At places over neither $\ell$ nor primes in $T$, $\kappa$ vanishes on inertia of $G$, so inertia fixes $r_i$. At the other places away from $q$ the hypothesis makes $x$ vanish on decomposition groups. These are the two local cases of L233. It gives

$$
m_{iu}=\operatorname{ord}_B(s(u)y_i)\in\mathbb Z,\qquad
C_i=\sum_{u\bmod N\ell}^{\times}m_{iu}u^e\psi(u),\qquad
C_i\big(2(a^e-1)x(\varphi)\big)=0.
$$

At $B$ choose $\pi^\ell=q$, written additively as $\ell\pi=q$. Since $\tau$ fixes $q$, $\tau\pi-\pi=\mu_\ell(j)$ for some $j\in\mathbb F_\ell$. For $u$ put $z_u=\kappa(s(u)^{-1}\tau s(u))$. By $\tau\in G$ the conjugation formula gives $z_u=\Upsilon_+(s(u))^{-1}z\in W$ with $\Upsilon_+=\mathrm{cyc}_\ell^{e+1}\psi$. The additive valuation of $\ell(m_{iu}\pi-s(u)r_i)$ at $B$ is $m_{iu}-m_{iu}=0$. By L29, applying $\tau-1$ to $m_{iu}\pi-s(u)r_i$ gives a principal unit. The Hilbert 90 identity and the action of $s(u)$ on roots of unity, which multiplies their exponents by $u$, identify this difference with
$\mu_\ell(m_{iu}j-u\,\operatorname{coord}_i(z_u))$。
By $q\ne\ell$, L33 gives $m_{iu}j=u\,\operatorname{coord}_i(z_u)$. Thus in $W$,

$$
u^e\psi(u)\sum_i(m_{iu}j)b_i
=\Upsilon_+(s(u))z_u=z.
$$

Sum over $u$ to get $\sum_i C_i(j b_i)=\varphi(N\ell)z$. Each $C_i$ annihilates the same nonzero vector, so each lies in the maximal ideal of the local ring $O$. Since $j b_i\in Oz$, the left side is $t z$ with $t$ in that ideal. As $\varphi(N\ell)$ is a unit, $t-\varphi(N\ell)$ is also a unit. It kills $z$, giving $z=0$. [Lean source · Extension, Hilbert 90, and the Artin condition](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=300#L284) · [Lean source · Local coordinates and cancellation of a unit](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=317#L301)

[Lean source](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=317#L279)

### L321 exists_frob_notMem

Let $K_m$ be the mod-$m$ cyclotomic kernel. It is open, and the open subgroups $U,V$ are closed. If $K_m$ were covered by the union of two subgroups, $K_m$ would be contained in one. Indeed, otherwise one could choose $x\in K_m\cap(V\setminus U)$ and $y\in K_m\cap(U\setminus V)$ and $xy$ would belong to neither. Hence the two noncontainment hypotheses give a nonempty open set $K_m\setminus(U\cup V)$. Apply `chebotarev` to it, excluding prime divisors of $m$, to obtain a place $A$ over $q$ with Frobenius $\sigma$ in the open set. Since $q\nmid m$ its mod-$m$ cyclotomic character is $q\bmod m$. By $\sigma\in K_m$, $q\equiv1\pmod m$ and $\sigma$ avoids both subgroups. [Lean source](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=326#L321) · [The open-set form of Chebotarev](/proof/notes?file=src%2FLib%2FClassField%2FChebotarev%2FFrobeniusFilter.lean#l22-chebotarev)

### L337 sum_floorDiff_dvd

If $n=0$ the quotient ring is zero and the assertion holds. Set $n=k+1$ and write $D=(a^{e+1}-1)X$,

$$
T_j=\sum_{0\le x<N\ell^j}\left\lfloor\frac{ax}{N\ell^j}\right\rfloor x^e\psi(x),
\qquad E=\ell^e\psi(\ell).
$$

By $\Upsilon(\mathrm{cmConj})=-1$ we have $\psi(-1)=-(-1)^e$, so use the second condition of `IsStickelbergerBound`. It supplies one $w\in O$ with $D\equiv2wT_j\bmod\ell^jO$ for $j=k,k+1$. Split $T_{k+1}$ into terms from units modulo $N\ell^{k+1}$, multiples of $\ell$, and the rest. Call the unit sum $U$. In the second part write $x=\ell y$, giving $E T_k$ after cancelling $\ell$ between numerator and denominator. In the rest, $x$ and $N$ are not coprime, hence $\psi(x)=0$. These parts are disjoint and give $T_{k+1}=U+E T_k$.

Since $e>0$, multiplying the congruence modulo $\ell^k$ by $E$ gives a congruence modulo $\ell^{k+1}$. Subtract to get $(1-E)D=2wU$ in the target quotient. In the unit sum, change variables by $x\mapsto-x$ in the part from $\lfloor a\langle-x/(N\ell^{k+1})\rangle\rfloor$. The weight $x^e\psi(x)$ changes sign by the preceding oddness identity. Taking standard representatives is compatible with negation in the quotient because the modulus is divisible by both $N$ and $\ell^{k+1}$. Hence the $\mathrm{floorDiff}$ sum in the quotient is $2U$. The element $E$ is nilpotent, so $1-E$ is invertible by the finite geometric sum. Thus $D=(w(1-E)^{-1})(2U)$, giving the divisibility. [Definition of the Stickelberger bound](/proof/notes?file=src%2FLib%2FCyclotomic%2FVoronoi%2FStickelbergerInteger.lean#l31-isstickelbergerbound) · [Lean source](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=360#L337)

### L367 nsmul_component_eq_zero

Suppose $4X^2z\ne0$. Take $z'=2X^2z$, still in $\mathrm{component}$. It vanishes on complex conjugation, where the inverse twist character is $-1$. The character value minus $1$ acts on $z'$ as $-4X^2 z\ne0$. By L204 and L321 there are $p\equiv1\bmod N\ell^\nu$, a place $B$ above $p$, and Frobenius $\sigma$ with $2X^2z(\sigma)\ne0$.

The first condition of `IsStickelbergerBound` gives $a\equiv1\bmod N$, $(a,\ell)=1$, and an integer $b$ with $X=(a^e-1)(a^{e+1}-1)b$. Since $a\ge1$, subtraction on the natural numbers agrees with subtraction after mapping into $O$. Take $J$ to be the Jacobi family for $a$ and choose $y=J([1]_M)$ at level $M=N\ell^\nu$. The cyclotomic kernel fixes $y$, and $y$ is a unit away from $p$. Apply L233 with $m=\ell^\nu$ and local witness $r=0$ to $z,y$. A Galois representative of $u$ sends $y$ to $J([u]_M)$, whose valuation at $B$ is $\mathrm{floorDiff}\ a([u]_M)$. Reciprocity gives $T\,2(a^e-1)z(\sigma)=0$ with $T$ the sum in L337. That lemma gives $T k=(a^{e+1}-1)X$ in $O/\ell^\nu O$. Multiply the reciprocity identity by $k b$ and substitute the factorization of $X$ to get $2X^2 z(\sigma)=0$, a contradiction. [Lean source](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=378#L367)

### L387 exists_detecting_points_component

Set $m=v_\ell(X)+1$ and suppose no $m$ Galois elements detect every nonzero cocycle in $\mathrm{component}$. By $\ell>N+e+3$ choose a generator modulo $\ell$ and use the Chinese remainder theorem to lift it to a positive $a$ with $a\equiv1\bmod N$. Since $0<e<e+1<\ell-1$, both $a^e-1$ and $a^{e+1}-1$ are units of $O$. Also $2$ and $\varphi(N\ell)=\varphi(N)(\ell-1)$ are units since their factors are prime to $\ell$. At a place above $\ell$, L220 supplies inertia $\gamma$ with $\Upsilon_+(\gamma)=a^{e+1}$, where $\Upsilon_+=\mathrm{cyc}_\ell^{e+1}\psi$. In particular $\Upsilon_+(\gamma)-1$ is invertible. [Lean source · Choosing units and an inertia element](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=402#L389)

**A finite set of auxiliary primes.** For a finite set of primes $T$ let $Y(T)$ be the module of cocycles with values in $O/\ell^m O$, character $\Upsilon_+$, and vanishing on $\mathrm{inertiaOff}(N,\ell,T)$. Write $Z=\{0\ne z\in\mathrm{component}:\ell z=0\}$. By L196 and L209, $Z$ and $Y(\varnothing)$ are finite since their coefficient modules are finite and the relevant cyclotomic kernels act trivially. For $z\in Z$, its value at complex conjugation vanishes and the character minus $1$ acts as $-2$, so by L204 no cyclotomic kernel lies inside its zero subgroup. For every pair $(y,z)$ with $y\in Y(\varnothing)$ having some nonzero value on the cyclotomic kernel modulo $aN\ell^m$, and $z\in Z$, apply L321 to choose $q\equiv1\bmod aN\ell^m$ and Frobenius $\sigma_q$ so $y(\sigma_q)$ and $z(\sigma_q)$ are nonzero. The primes form a finite set $Q$, with a place and Frobenius retained for each pair. [Lean source · Finite pairs and Chebotarev](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=413#L403) · [Lean source · Assembling $Q$](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=439#L435)

**Enlarging the set of primes.** Say a finite set $T$ satisfies $J$ when every $r\in T$ is $1\bmod N\ell$ and every $y\in Y(T)$ killed by $\ell$ belongs to $Y(\varnothing)$. If $r\equiv1\bmod N\ell$ take a Frobenius $\sigma_r$ at any place above the prime. For $z\in Z$ with $z(\sigma_r)=0$, $z$ vanishes on every decomposition group above $r$. Indeed, these places are conjugate, and $\sigma_r$ fixes the $N\ell$-th roots, so L196 and the conjugation formula give vanishing of $z$ on all the conjugate Frobenius elements. Inertia fixes the $N$-th roots and lies away from $\ell$, so $z$ vanishes on inertia as well. Inertia and Frobenius generate a dense subgroup of the decomposition group, and the zero subgroup of $z$ is closed. This proves the assertion.

Now if $J(T)$ and $|T|\le m$, the contrary hypothesis gives a nonzero cocycle $x$ vanishing at each $\sigma_r$. Take its last nonzero multiple by a power of $\ell$, denoted $z$, which exists by $\ell^\nu x=0$. Then $z\in Z$ and it vanishes on every decomposition group above $T$. If also $q\equiv1\bmod N\ell$ and $z$ is nonzero on a decomposition group above $q$, then $q\notin T$ and $J(T\cup\{q\})$. To show the latter, take $y\in Y(T\cup\{q\})$ killed by $\ell$. At every Frobenius above $q$, $z$ is nonzero, since vanishing at one would by the preceding argument imply vanishing on all the decomposition groups above $q$. Hence $2(a^e-1)z$ is also nonzero there. By L279, $y$ vanishes on inertia above $q$. Away from $q$, a place above $T$ has decomposition group killed by $z$, and the other places satisfy the other branch of L279. Together with the original vanishing of $y$, this gives $y\in Y(T)$, and $J(T)$ then gives $y\in Y(\varnothing)$. [Lean source · Frobenius detection and enlarging the set of primes](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=434#L414)

**Descending induction.** At $T=\varnothing$ take $z\in Z$ as above and apply L204 and L321 to choose
$p\equiv1\bmod(N\ell^m\prod_{q\in Q}q)$ and Frobenius $\tau$ at $B$ with $z(\tau)\ne0$. The enlargement property gives $J(\{p\})$. Use L64 with parameters $a,\gamma,p,Q$ to construct $\kappa_S$ for $S\subseteq Q$, retaining the special value formula for the empty set.

Induct downwards from $i=m$ to show that $S\subseteq Q$, $|S|\le i$, and $J(\{p\}\cup S)$ imply $\ell^i\kappa_S\in Y(\varnothing)$. At the starting value, $\ell^m$ kills the coefficient module. Suppose this holds at $i+1$ and take $S$ satisfying the conditions. Set $y=\ell^{i+1}\kappa_S\in Y(\varnothing)$. If $y\ne0$, then $y(\gamma)=0$ and $\Upsilon_+(\gamma)-1$ is a unit. By L204 there is a nonzero value of $y$ on the cyclotomic kernel modulo $aN\ell^m$. By $|\{p\}\cup S|\le i+1\le m$ the preceding argument supplies $w\in Z$ vanishing on all decomposition groups above $\{p\}\cup S$. The prime $q\in Q$ and Frobenius $\sigma_q$ for $(y,w)$ satisfy $q\notin\{p\}\cup S$ and $J(\{p\}\cup S\cup\{q\})$ since $w(\sigma_q)\ne0$. By L64 there is an inertia element $\rho$ above $q$ with $\kappa_{S\cup\{q\}}(\rho)=\kappa_S(\sigma_q)$. Apply the induction hypothesis at $i+1$ to $S\cup\{q\}$. Its $\ell^{i+1}$ multiple is zero at $\rho$ because $q\equiv1\bmod N\ell$ and the multiplied cocycle belongs to $Y(\varnothing)$. This contradicts $y(\sigma_q)\ne0$. Therefore $y=0$, so $\ell^i\kappa_S$ is killed by $\ell$. It belongs to $Y(\{p\}\cup S)$, and the definition of $J$ gives the claim. [Lean source · The auxiliary prime $p$ and descending induction](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=449#L435)

Take $i=0,S=\varnothing$ to get $\kappa_\varnothing\in Y(\varnothing)$. It vanishes on inertia at $B$ by $p\equiv1\bmod N\ell$. The empty-set formula of L64 says that $\Upsilon_+(\gamma)-1$ kills the sum in L337, so that sum is zero in $O/\ell^m O$. L337 gives $\ell^m\mid (a^{e+1}-1)X$ in $O$. Cancel the unit $a^{e+1}-1$. Write $X=\ell^{m-1}X'$ with $X'$ prime to $\ell$. Since $O$ is a characteristic-zero domain, cancel $\ell^{m-1}$ to obtain $\ell\mid X'$ in $O$. As $X'$ is a unit in $O$, $\ell$ is also a unit. An element of $Z$ is then both killed by $\ell$ and nonzero, a contradiction. Thus the desired $m$ detecting points exist. [Lean source · The final divisibility contradiction](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=452#L449)

[Lean source](/?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean&view=source&end=452#L387)
