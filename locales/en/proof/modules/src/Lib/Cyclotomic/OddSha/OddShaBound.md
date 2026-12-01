# Length bounds for the odd Tate–Shafarevich module over a CM field

Use the single coordinate to identify the rank-one Tate-twisted module with $O/\ell^nO$. Write $\varphi$ for Euler's totient function and $h_K$ for the class number of $K$.

### L19 exists_detecting_points_cocycles

**Choose and count the points.** Let $N\ge1$, $E\subseteq\mathbb Q(\mu_N)$, and let $\ell$ be prime. Set $M=N\ell^2$ and $K=\mathbb Q(\mu_M)$. Since $M>2$, the field $K$ is totally complex. By $E\subseteq\mathbb Q(\mu_N)\subseteq K$, the inclusion $j:G_K\to G_E$ has image equal to the kernel of the cyclotomic character modulo $M$, denoted $f$ on $G_E$. Let $S_K$ be the places of $K$ above $\ell$. The subgroup of finite idèles that are $M$th powers at the places of $S_K$ has finite nonzero index $I$. Apply the detection lemma for homomorphisms with $K,S_K,M$ to obtain points $b_i\in G_K$ and integers $m_i\ge2$ with $\prod_i m_i\mid h_K I$. These points detect all locally constant homomorphisms killed by $M$ and unramified outside $S_K$. Form $s$ from the points $j(b_i)$ and one preimage of each value in the image of $f$. Assign an arbitrary default value to each unit class outside the image, so the total is at most $\varphi(M)+\#\{i\}$. [Lean source · Choice of the points](/?file=src%2FLib%2FCyclotomic%2FOddSha%2FOddShaBound.lean&view=source&end=33#L23) · [Index bound for the idèle subgroup](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FAvatars.lean#l44-index_pow_at_places_le) · [Detection lemma for homomorphisms](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FAvatars.lean#l213-exists_detecting_points_hom)

Put $d=[K:\mathbb Q]=\varphi(M)\le M$. The sum of the products of ramification indices and residue degrees at the primes over $\ell$ equals $d$, with each summand at least $1$. Hence $|S_K|\le d$. The cyclotomic discriminant formula gives $|\operatorname{disc}(K)|\le M^d$. Use the class-number bound $(2^d|\operatorname{disc}(K)|)^{d+1}$, the index bound $M^{2|S_K|+d}$, and $M\le2^M$ to obtain

$$
2^{\#\{i\}}\le\prod_i m_i\le h_K I
\le (2^{M+M^2})^{M+1}\,2^{3M^2}
=2^{M^3+5M^2+M}.
$$

Thus $|s|\le M^3+5M^2+2M\le M^4$. For the last inequality use $M\ge3$, which gives $M^3-M^2-5M-2\ge 2M^2-5M-2\ge M-2$. If $N\le y,\ell\le y^2$, then $M\le y^5$, so $|s|\le y^{20}$. [Lean source · Bound on the number of points](/?file=src%2FLib%2FCyclotomic%2FOddSha%2FOddShaBound.lean&view=source&end=47#L34) · [Class-number bound](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FClassNumberBound.lean#l10-classnumber_le)

**Detect the cocycle.** Fix the coefficient ring and twist, and let a Selmer cocycle $z$ vanish on $s$. Induct on $k$ for $z$ satisfying $\ell^k z=0$, taking $k=n$ at the end. The case $k=0$ gives $z=0$. Suppose $\ell^{k+1}z=0$. Then $Mz$ still satisfies the Selmer conditions and vanishes on $s$. It is killed by $\ell^k$ since $\ell\mid M$, so induction gives $Mz=0$. For $u\in G_K$ the cyclotomic character modulo $M$ takes value $1$. With the trivial Dirichlet character, L196 shows that the Tate twist action of $j(u)$ on the values of $z$ is trivial. The cocycle identity gives $z(j(u)g)=z(j(u))+z(g)$, so $z\circ j$ is a locally constant homomorphism. At a place of $K$ outside $\ell$, the place below in $E$ also lies outside $\ell$, and the inertia group in $G_K$ maps to the corresponding inertia group in $G_E$. The Selmer condition makes $z\circ j$ vanish on these groups. It is killed by $M$ and vanishes at all $b_i$, so the detection lemma gives $z\circ j=0$. For any $g\in G_E$, let $c\in s$ be the chosen preimage of $f(g)$. Then $gc^{-1}=j(u)$ for some $u\in G_K$, giving $z(g)=z(j(u))+z(c)=0$. [Lean source · Induction on the power of $\ell$](/?file=src%2FLib%2FCyclotomic%2FOddSha%2FOddShaBound.lean&view=source&end=57#L48) · [Triviality of the twist action](/proof/notes?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean#l196-cycpowdirichlet_smul_eq_self)

[Lean source](/?file=src%2FLib%2FCyclotomic%2FOddSha%2FOddShaBound.lean&view=source&end=57#L19)

### L69 exists_length_shaOdd_le

**Construct a common bound.** Let $N\ge1$ and let $E\subseteq\mathbb Q(\mu_N)$ be a CM field. We seek one $1\le X\le 2^{4(N+t+3)^{27}}h_E$ such that for every prime $\ell$, every $0\le e<t$, and every $n$, the length of $\mathrm{shaOdd}(\ell,E,O,e,n)$ is at most $v_O(X)$. The coefficient ring $O$ is a characteristic-zero discrete valuation ring over $\mathbb Z_\ell$ with each $O/\ell^mO$ finite, and it contains a primitive root of unity of order the exponent of $(\mathbb Z/N\mathbb Z)^\times$. Put $y=N+t+3$. For $0<e<t$ choose $X_e>0$ with $X_e\le2^{(N+e+3)^6}$ and $\mathrm{IsStickelbergerBound}(N,e,X_e)$. Define

$$
Y_e=4\varphi(N)\cdot 4X_e^2,\qquad
X=\left(\prod_{0<e<t} Y_e\right)^{y^{20}}h_E.
$$

All factors and the class number are positive, with empty product $1$. We have $X_e\le2^{y^6}$ and $16\varphi(N)\le16y\le2^{y+4}\le2^{2y^6}$ since $y\ge4$. Thus $Y_e\le2^{4y^6}$, and there are at most $y$ factors. Raising the product to $y^{20}$ and multiplying by $h_E$ gives $X\le 2^{4y^{27}}h_E$. [Existence of the Stickelberger integer](/proof/notes?file=src%2FLib%2FCyclotomic%2FVoronoi%2FStickelbergerInteger.lean#l70-exists_isstickelbergerbound) · [Lean source · Integer bound](/?file=src%2FLib%2FCyclotomic%2FOddSha%2FOddShaBound.lean&view=source&end=79#L73)

**The zero twist.** When $e=0$, the Tate twist acts trivially, so the cocycle is a homomorphism. The local vanishing condition in $\mathrm{shaOdd}$ makes it zero on inertia above $\ell$, and the Selmer unramified condition makes it zero on inertia elsewhere. Apply `exists_detecting_points_hom` to the totally complex field $E$ with an empty set of places and $m=0$. The index is then $1$ and every homomorphism satisfies $0z=0$. Take the detecting points and the integers $m_i$ annihilating their evaluations. Then $\prod_i m_i\mid h_E$. By `length_le_of_detecting_points`, evaluation at those points is injective, giving module length at most $v_O(\prod_i m_i)\le v_O(h_E)\le v_O(X)$. [Lean source · The zero twist](/?file=src%2FLib%2FCyclotomic%2FOddSha%2FOddShaBound.lean&view=source&end=85#L80) · [Length bound from evaluations at detecting points](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean#l150-length_le_of_detecting_points)

**Character decomposition for a positive twist.** Fix $0<e<t$. Write $c$ for complex conjugation, let $\iota:G_E\hookrightarrow G_{\mathbb Q}$ be the closed embedding by scalar restriction, and let $K_N$ be the kernel of the cyclotomic character modulo $N$. We have $K_N$ contained in $\iota(G_E)$. Choose lifts $s(u)$ for the character modulo $N$ with $s(1)=1$, obtained by dividing any set of lifts by the original $s(1)$. Write $\beta(g)=cgc^{-1}g^{-1}$. Since the cyclotomic character has abelian image, $u\beta(g)u^{-1}$ belongs to $K_N$. Define $b(u,g)\in G_E$ as its unique lift along $\iota$. Its $\ell$-adic cyclotomic character equals $1$. Thus for $x\in\mathrm{shaOdd}$, we have $x(b(u,g)k)=x(b(u,g))+x(k)$. Define

$$
\Upsilon_\psi=\mathrm{cyc}_\ell^e\psi,\qquad
T_\psi(u,g)=\Upsilon_\psi(u)x(b(u,g)),\qquad
z_\psi(g)=\sum_{u\in(\mathbb Z/N\mathbb Z)^\times}T_\psi(s(u),g).
$$

The map $b(u,\cdot)$ is continuous because it is given by continuous group operations after the closed embedding $\iota$. Hence $z_\psi$ is locally constant. Take $v\in K_N$ and compare $vu$ with $u$ for this $v$. The element $b(vu,g)$ is the conjugate of $b(u,g)$ by the lift of $v$ in $G_E$. Because the cyclotomic character of $b(u,g)$ equals $1$, the cocycle conjugation formula multiplies the value of $x$ by the inverse Tate scalar $\mathrm{cyc}_\ell(v)^{-e}$. This cancels $\Upsilon_\psi(v)=\mathrm{cyc}_\ell(v)^e$, so $T_\psi(vu,g)=T_\psi(u,g)$. From $\beta(gh)=\beta(g)g\beta(h)g^{-1}$ we get $b(u,gh)=b(u,g)b(ug,h)$ and therefore
$T_\psi(u,gh)=T_\psi(u,g)+\Upsilon_\psi(g)^{-1}T_\psi(ug,h)$。
Right multiplication by $g$ permutes the classes of the cyclotomic quotient modulo $N$. Summing gives $z_\psi(gh)=z_\psi(g)+\Upsilon_\psi(g)^{-1}z_\psi(h)$. [Lean source · Construction and the cocycle identities](/?file=src%2FLib%2FCyclotomic%2FOddSha%2FOddShaBound.lean&view=source&end=105#L86)

Because $\beta(c)=1$, we have $z_\psi(c)=0$. The remaining local vanishing conditions concern $g\in K_N$. Let $w_u$ be the lift of $ugu^{-1}$ in $G_E$. Then $b(u,g)w_u=w_{uc}$. If $g$ is an inertia element away from $\ell$, then $w_u$ belongs to inertia at the conjugate place, whose place below in $E$ is still away from $\ell$. If $g$ belongs to a decomposition group above $\ell$ and has cyclotomic character $1$, then $w_u$ satisfies the corresponding conditions over $E$. The first case uses the Selmer unramified condition and the second uses $\mathrm{shaLocalSet}$ for the positive twist. Thus $x(w_u)=0$ for all $u$, giving $x(b(u,g))=x(w_{uc})-x(w_u)=0$. Hence $z_\psi\in\mathrm{component}(\ell,e,\psi,n)$. [Lean source · Local vanishing conditions](/?file=src%2FLib%2FCyclotomic%2FOddSha%2FOddShaBound.lean&view=source&end=112#L106) · [Local conditions of the original module](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FSelmerDefs.lean#l91-shalocalset "Starts at the first subsection for these definitions or lemmas")

If all $z_\psi$ with $\Upsilon_\psi(c)=-1$ vanish, every $z_\psi$ takes the same value at $\iota(g)$ and $\iota(\mathrm{conjGal}(g))$. This holds for the odd terms by vanishing. The other characters take value $1$ at $c$ since $c^2=1$ and $O$ is a domain. For these characters the cocycle law and $z_\psi(c)=0$ give equality. The hypothesis on roots of unity gives `sum_characters_eq`. Summing over $\psi$ cancels all weights except at $u=1$. At $u=1$ we have $b(1,\iota(g))g=\mathrm{conjGal}(g)$, so

$$
\sum_\psi z_\psi(\iota(g))
=\varphi(N)\big(x(\mathrm{conjGal}(g))-x(g)\big).
$$

Compare the equations for $g$ and $\mathrm{conjGal}(g)$. Since this conjugation is an involution and $x(\mathrm{conjGal}(g))=-x(g)$, the result is $4\varphi(N)x=0$. This gives a common annihilator $Y_e$ for all $x$. Indeed, L367 says that $4X_e^2$ kills each odd $z_\psi$, and the map $x\mapsto z_\psi$ is linear. Apply the preceding argument to $4X_e^2x$. [Lean source · Character orthogonality and annihilation](/?file=src%2FLib%2FCyclotomic%2FOddSha%2FOddShaBound.lean&view=source&end=125#L113) · [Annihilator of the cyclotomic component](/proof/notes?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean#l367-nsmul_component_eq_zero)

**Number of detecting points and length.** If $\ell\le y^2$, use L19 for at most $y^{20}$ points, since $\mathrm{shaOdd}$ is a submodule of the Selmer module in that lemma. If $\ell>y^2$, then $\ell>N+e+3$. The detection theorem for cyclotomic components gives $v_\ell(X_e)+1$ points $\gamma_{\psi,i}$ for each component $z_\psi$ with $\Upsilon_\psi(c)=-1$. In $G_E$ take $b(s(u),\gamma_{\psi,i})$ for all $u$, these $\psi$, and indices $i$. If $x$ vanishes at these points, each of the indicated components vanishes at its detecting points and hence identically. Thus $4\varphi(N)x=0$. Also $\ell^n x=0$, and $4\varphi(N)\le4N<y^2<\ell$ makes the two integers coprime, so $x=0$. There are $\varphi(N)\le y$ units modulo $N$ and the same number of Dirichlet characters. From $X_e\le2^{y^6}\le\ell^{y^6}$ we get $v_\ell(X_e)+1\le y^6+1\le y^{18}$. Thus this case also uses at most $y^{20}$ points.

In both cases the evaluation at each point is killed by $Y_e$. Apply `length_le_of_detecting_points` and the count to bound the length by $v_O(Y_e^{y^{20}})$. Since $0<e<t$, we have $Y_e^{y^{20}}\mid X$, so this length is at most $v_O(X)$. This completes the common estimate for every $e<t$ and every $\ell,n,O$. [Lean source · Detecting point count and length estimate](/?file=src%2FLib%2FCyclotomic%2FOddSha%2FOddShaBound.lean&view=source&end=134#L121) · [Detecting points for a cyclotomic component](/proof/notes?file=src%2FLib%2FCyclotomic%2FKolyvagin%2FComponentBound.lean#l387-exists_detecting_points_component)

[Lean source](/?file=src%2FLib%2FCyclotomic%2FOddSha%2FOddShaBound.lean&view=source&end=134#L69)
