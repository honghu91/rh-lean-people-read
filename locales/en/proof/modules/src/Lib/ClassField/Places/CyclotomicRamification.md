# Cyclotomic character values realized by local inertia

### L14 exists_cyclotomicGp_eq_of_isClosed

The local absolute Galois group is compact, so a closed subset $S$ is compact. The cyclotomic character is continuous, so the image of $S$ is closed in $\mathbb Z_p$. For each $k$ choose a primitive $p^{k+1}$-th root of unity $\zeta$. The hypothesis supplies $g_k\in S$ with $g_k\zeta=\zeta^a$. Its cyclotomic character is therefore congruent to $a$ modulo $p^{k+1}$. These character values converge to $a$ in the $p$-adic metric. Closedness gives membership of $a$ in the image, so a single $g\in S$ realizes this value. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicRamification.lean&view=source&end=21#L14)

### L25 exists_inertia_cyclotomicGp_eq

Let $\zeta$ be a primitive $p^{k+1}$-th root of unity and put $d=\varphi(p^{k+1})$. The set of primitive roots of that order translated by subtracting $1$ has at most $d$ elements and contains the inertia orbit of $\zeta-1$. The formula `norm_zeta_sub_one_pow` shows that the valuation of $\zeta-1$ raised to the power $d$ equals the valuation of the uniformizer $p$. Since $(a,p)=1$, the root $\zeta^a$ is primitive, so $\zeta^a-1$ lies in this set. By `exists_inertia_smul_eq_of_orbit_subset`, some inertia element sends $\zeta-1$ to $\zeta^a-1$, and hence sends $\zeta$ to $\zeta^a$. The inertia group is closed, so apply L14 to it. [Lean source](/?file=src%2FLib%2FClassField%2FPlaces%2FCyclotomicRamification.lean&view=source&end=30#L25)
