# Frobenius at places of prime norm and its filter

### L22 chebotarev

Let $W$ be a nonempty open subset of the absolute Galois group and $S$ a finite set of finite places. Choose $g\in W$ and use the profinite topology to choose an open normal subgroup $U$ with $gU\subseteq W$. Put $H=\langle g\rangle U$ and $L=\Omega^H$. By the second isomorphism theorem, the finite group $H/U$ is a cyclic quotient of $\langle g\rangle$. Thus there is a continuous character $\chi:H\to\mathbb Q/\mathbb Z$ with kernel $U$. Surjectivity of the Artin map gives a finite idele $a$ such that $\operatorname{Art}_L(a)$ is the image of $g$ in the abelianization of $H$.

The character $\chi\circ\operatorname{Art}_L$ on finite ideles has open kernel containing the totally positive principal ideles and the norms from $\Omega^U/L$. Apply `second_inequality` to its kernel with specified coset representative $a^{-1}$. This gives infinitely many places $w$ of $L$ of prime norm such that the uniformizer idele $\varpi_w a$ lies in the kernel. Only finitely many $w$ lie above the prescribed finite set $S$. Away from finitely many places, inertia for the extension $\Omega^U/K$ is trivial, so inertia in the absolute Galois group lies in $U$. Thus we can choose $w$ such that its place $v$ below lies outside $S$ and the inertia groups over $v$ lie in $U$.

The residue cardinality at $w$ is that at $v$ raised to $f(w/v)$. Since it is prime, $f(w/v)=1$, so the residue cardinalities are equal. Choose $A$ above $w$ and take an arithmetic Frobenius $\sigma$ whose inverse $\sigma^{-1}$ gives the local Artin image of $\varpi_w$ in the abelianization. Since $\varpi_w a$ lies in the kernel, $\chi(\sigma)=\chi(g)$. Thus $\sigma\in gU\subseteq W$. The equality of the residue cardinalities makes $\sigma$ an arithmetic Frobenius at $A$ over $v$ as well. Every other arithmetic Frobenius $\tau$ there differs from $\sigma$ by inertia and therefore also lies in $gU$. [Prime-norm places supplied by the second inequality](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean#l64-second_inequality) · [Lean source · selecting a Frobenius in the prescribed coset](/?file=src%2FLib%2FClassField%2FChebotarev%2FFrobeniusFilter.lean&view=source&end=41#L22)

### L45 FrobeniusDatum

A datum consists of a finite place $w$ of $E$ of prime norm, a valuation ring $A$ above it, and $s\in G_E$. The inverse $s^{-1}$ acts on the residue field of $A$ by raising to the residue cardinality of $w$. Thus $s$ is geometric Frobenius. [Lean source](/?file=src%2FLib%2FClassField%2FChebotarev%2FFrobeniusFilter.lean&view=source&end=47#L45)

### L51 mostFrobenii

Call a subset $X$ large if each nonempty open $V\subseteq G_E$ has a nonempty open subset $O$ such that, apart from finitely many places, all geometric Frobenius data with Frobenius in $O$ belong to $X$. The whole space satisfies this. Any superset of $X$ uses the same $O$ and finite exceptions. If both $X,Y$ satisfy the condition, first choose $O_X$ for $X$ inside $V$, then shrink $O_X$ to $O_Y$ for $Y$. Excluding both finite sets of places gives the condition for $X\cap Y$ in $O_Y$. Hence the large sets form a filter. [Lean source · closure under supersets and finite intersections](/?file=src%2FLib%2FClassField%2FChebotarev%2FFrobeniusFilter.lean&view=source&end=54#L51)

### L58 mostFrobeniiAt

Pull the neighborhood filter of $g$ back along $(w,A,s)\mapsto s$ and take its infimum with the filter in L51. The resulting filter imposes both the almost-all-places condition and convergence of Frobenius to $g$. [Lean source](/?file=src%2FLib%2FClassField%2FChebotarev%2FFrobeniusFilter.lean&view=source&end=59#L58)

### L63 tendsto_mostFrobeniiAt

By L58 the filter contains the pullback under the Frobenius projection of each neighborhood of $g$. Thus the projection converges to $g$ along this filter. Compose with continuity of $f$ at $g$ to get convergence of $f(s)$ to $f(g)$. [Lean source](/?file=src%2FLib%2FClassField%2FChebotarev%2FFrobeniusFilter.lean&view=source&end=65#L63)

### L67 eventually_mostFrobenii

Choose the finite exceptional place set outside which $p$ holds. For every nonempty open $V$ take $O=V$. Away from the finite set, each datum with Frobenius in $O$ satisfies $p(w)$ and therefore satisfies $q$ by $H$. This is the large-set condition in L51. [Lean source](/?file=src%2FLib%2FClassField%2FChebotarev%2FFrobeniusFilter.lean&view=source&end=68#L67)

### L72 mostFrobenii_push

Choose a nonempty open $V$ in the target Galois group. If $\phi^{-1}(V)$ is empty, no datum with Frobenius in $V$ comes from $E$, and we may use $V$ itself. Otherwise apply the large-set condition for $X$ inside $\phi^{-1}(V)$ to obtain a nonempty open subset $O$ and a finite exceptional set $S$. Since $\phi$ is an open embedding, $\phi(O)$ is nonempty and open in $V$. After excluding the finite set $\pi(S)$, a source datum satisfying the two matching conditions has its place outside $S$ and, by injectivity of $\phi$, its Frobenius in $O$. It therefore belongs to $X$. [Lean source · transporting the exceptional set and the open subset](/?file=src%2FLib%2FClassField%2FChebotarev%2FFrobeniusFilter.lean&view=source&end=76#L72)

### L78 dense_of_mostFrobenii

In any nonempty open $V$, the large-set hypothesis gives a nonempty open $O$. The geometric Frobenius data of prime norm with Frobenius in $O$ satisfy $p$ away from finitely many places. Apply L22 to $O^{-1}$ and those exceptional places. It gives an arithmetic Frobenius $\sigma\in O^{-1}$. Its inverse is a geometric Frobenius in $O$, so $p(\sigma^{-1})$ holds. Hence every nonempty open set meets $\{g:p(g)\}$, proving density. [Lean source · using prime-norm Frobenius in every open set](/?file=src%2FLib%2FClassField%2FChebotarev%2FFrobeniusFilter.lean&view=source&end=80#L78)

### L82 Typeclass instance at line 82

Recast the pullback of neighborhoods in L58 using the image filter under the Frobenius projection. Every member of the image filter is dense by L78 applied to its membership predicate. Each dense set intersects every neighborhood of $g$. Hence the infimum of the image filter with the neighborhood filter is nonbottom. By the nonbottom criterion for image and pullback filters, `mostFrobeniiAt` is nonbottom. [Lean source](/?file=src%2FLib%2FClassField%2FChebotarev%2FFrobeniusFilter.lean&view=source&end=83#L82)
