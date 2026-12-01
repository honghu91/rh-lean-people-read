# The action of Frobenius on roots of unity

### L11 isUniformiser_ell

On $\mathbb Q_\ell$ the norm of $\ell$ is $\ell^{-1}$. By discreteness of the $\ell$-adic norm, $|x|_\ell<1$ is equivalent to $|x|_\ell\le\ell^{-1}$. The valuation on the algebraic closure induces the same comparison on $\mathbb Q_\ell$. This is the uniformizer condition for $\ell$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FFrobeniusOnRoots.lean&view=source&end=12#L11)

### L14 valuation_natCast_eq_one

A natural number $M$ is an $\ell$-adic integer, so its valuation is at most $1$. The norm on the algebraic closure extends the $\ell$-adic norm. Since $\ell\nmid M$, the $\ell$-adic norm of $M$ is $1$, and the valuation in the extension is also $1$. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FFrobeniusOnRoots.lean&view=source&end=15#L14)

### L17 apply_eq_pow_of_isFrob

Let $\varphi$ be an arithmetic Frobenius inducing the $q$th power on the residue field. From $\ell\nmid M$ we get $M\ne0$, and L14 gives valuation $1$ for $M$. The lemma `IsFrob.cycCharMod_eq` gives the cyclotomic character of $\varphi$ modulo $M$ as $q$. Its action formula therefore gives $\varphi(z)=z^q$ for each $z$ with $z^M=1$. [Cyclotomic character of Frobenius modulo the modulus](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicCharacter.lean#l74-isfrobcyccharmod_eq) · [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FFrobeniusOnRoots.lean&view=source&end=18#L17)

### L20 exists_apply_eq_pow

Assume $\ell\nmid M$ and $z^M=1$. By `IsLocalGalois.frobenius_spec` choose an arithmetic Frobenius $\varphi$. The elements $\varphi^n i$, with $i$ in the inertia group, are dense in the absolute Galois group. The residue field has $\ell$ elements, so $\varphi^ni$ induces the $\ell^n$th power there. By L17 this gives $(\varphi^n i)(z)=z^{\ell^n}$. The orbit map at the fixed algebraic element $z$ is locally constant. Hence the set of group elements with value in $\{z^{\ell^n}:n\in\mathbb N\}$ is closed. It contains the dense subset and thus equals the whole group. [Density of Frobenius powers times inertia](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FLocalFrobenius.lean#l81-islocalgaloisfrobenius_spec) · [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FFrobeniusOnRoots.lean&view=source&end=23#L20)
