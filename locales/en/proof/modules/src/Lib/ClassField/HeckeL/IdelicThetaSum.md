# Adelic tent functions and a theta-sum estimate

### L15 principalIdeles

Send each element of $K^\times$ to the product of the two unit groups using the infinite-place embedding and the finite principal idele. Take the image subgroup of this multiplicative homomorphism. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FIdelicThetaSum.lean&view=source&end=16#L15)

### L22 ideleModule

Take the absolute determinant of multiplication by the infinite component on the real adelic algebra, and the absolute module of the finite idele. Their product is $\operatorname{mod}(a)$, and both factors are multiplicative. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FIdelicThetaSum.lean&view=source&end=23#L22)

### L27 adelicTent

Write $T_r$ for the function. If $d(x_f-1)$ lies in the finite integral adeles $\widehat O_K$, put $T_r(x)=\max(r-\operatorname{dist}(x_\infty,1),0)$. In the remaining case take $0$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FIdelicThetaSum.lean&view=source&end=28#L27)

### L30 Derived instance L30

The coordinates of $\operatorname{mixedSpace}(K)$ are in $\mathbb R$ at real places and $\mathbb C$ at complex places, with finitely many of each. Both coordinate metrics are complete and separable, and their finite product has a compatible complete separable metric. Unfolding `mixedSpace` gives its `PolishSpace` structure. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FIdelicThetaSum.lean&view=source#L30)

### L32 ideleModule_pos

Multiplication by the infinite component is invertible, so its absolute determinant is positive. The finite idele module is also positive, making the product positive. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FIdelicThetaSum.lean&view=source&end=33#L32)

### L35 continuous_ideleModule

Taking the infinite component and forming its multiplication operator are continuous, as are taking the determinant and absolute value. The finite idele module is continuous by `continuous_ideleAbs`. The product is continuous as well. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FIdelicThetaSum.lean&view=source&end=37#L35)

### L39 continuous_adelicTent

The subring $\widehat O_K$ is open and compact, hence closed. The finite-component condition is the inverse image of this clopen set under the continuous map $x\mapsto d(x_f-1)$. On the resulting open set the tent function is the maximum of a continuous distance expression and zero. It vanishes on the open complement. Thus it is continuous everywhere. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FIdelicThetaSum.lean&view=source&end=40#L39)

### L42 measurePreserving_idele_mul

At infinity use `map_linearMap_addHaar_eq_smul_addHaar`. The pushforward multiplies Haar measure by the inverse absolute determinant of multiplication. At finite places `map_smul_eq_inv_distribHaarChar_smul` and `genIndex_eq_inv_finIdeleAbs` give the inverse module of the finite idele. Pushing forward the product measure multiplies these factors, giving $\operatorname{mod}(a)^{-1}$ times the original measure. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FIdelicThetaSum.lean&view=source&end=48#L42)

### L50 ideleModule_principal_eq_one

For the principal idele of $x\in K^\times$, the finite module is $|N_{K/\mathbb Q}(x)|^{-1}$. In the real basis extended from an integral basis, multiplication by the embedded $x$ has the matrix of multiplication over $K$ with entries mapped to the reals. Thus the infinite module is $|N_{K/\mathbb Q}(x)|$ and their product is $1$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FIdelicThetaSum.lean&view=source&end=53#L50)

### L55 hasCompactSupport_adelicTent_mul

If $T_r(a x)\ne0$, then $(a x)_\infty$ lies in the closed ball of radius $r$ about $1$ and $(a x)_f\in1+d^{-1}\widehat O_K$. Both sets are compact and their preimages under the respective multiplication homeomorphisms are compact. The nonzero set lies in the product of these preimages, which is compact and closed, so it also contains the support. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FIdelicThetaSum.lean&view=source&end=57#L55)

### L62 exists_abs_sub_thetaSum_le

Assume $0<r<1$. Let $j$ be the additive diagonal embedding of $K$ in the full adeles and let $D=[K:\mathbb Q]>0$. Choose a fundamental domain $F$ of volume $1$ contained in the product of the infinite-place closed ball $\overline B(0,R)$ and $\widehat O_K$, with $R>0$. The lattice $j(K)$ is discrete. Forgetting the unit structure gives a continuous injection from the principal ideles to $j(K)$, so the principal ideles are discrete too. Set [Adelic fundamental domain](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean#l92-exists_hasfunddomain)
$$
B_\rho=\{x:\|x_\infty\|<\rho,\ d x_f\in\widehat O_K\}.
$$
The set $B_{r/6}$ is an open neighbourhood of zero and hence has positive Haar measure. Choose an integer $n>0$ with $n\operatorname{vol}(B_{r/6})>1$. Put $\delta=1/D$ and $C=R n^\delta$. For a module $l>0$, set $t=(nl)^\delta$ and take
$$
i=\int T_{(r-Rtr)/3}(x)\,d(l^{-1}\operatorname{vol})(x).
$$

Let $b$ have module $l$. The volume of the infinite ball scales by $t^D$, so L42 makes the preimage of $B_{t r/6}$ under multiplication by $b$ have volume $n\operatorname{vol}(B_{r/6})>1$. Blichfeldt's lemma `exists_ne_zero_vadd_eq` yields two points in this preimage whose difference is a nonzero element of $j(K)$. Write it as a principal idele $\gamma$. Subtracting the images of these two points gives $c=b\gamma$ with $\|c_\infty\|<tr/3$ and $d c_f\in\widehat O_K$. By L50 we have $\operatorname{mod}(c)=l$. Thus L42 expresses $i$ as the Haar integral of $x\mapsto T_{(r-Rtr)/3}(cx)$.

Split this integral over the translates $y+F$ with $y\in j(K)$. For $z\in F$, put $x=cy$, $w=cz$ and $\varepsilon=Rt$. Then $\|w_\infty\|\le\varepsilon r/3$ and $d w_f$ is integral. Hence the tents at $x$ and $x+w$ have the same finite-component condition. If it fails both values are zero. Otherwise let $s=\operatorname{dist}(x_\infty,1)$ and $s'=\operatorname{dist}(x_\infty+w_\infty,1)$, so $|s-s'|\le\varepsilon r/3$. Reducing the radius $r/3$ by $\varepsilon r/3$ gives $T_{(r-Rtr)/3}(x+w)\le T_{r/3}(x)$ with difference at most $2\varepsilon r/3$. Both values vanish for $s\ge r/3$. For $s<r/3$ we have $r-s\ge 2r/3$. Thus the absolute difference is bounded pointwise by $\varepsilon T_r(cy)$. Since each translated fundamental domain has volume $1$, this also bounds the difference between its integral and the constant $T_{r/3}(cy)$.

By L55 and discreteness of the lattice, the sum over lattice points has finite support. Take the radii $\rho=r/3$ and $\rho=r$. Then $T_\rho(0)=0$ since $\rho<1$, so the sum over $j(K)$ may be taken over the principal ideles. Multiplication by the principal idele $\gamma$ merely permutes that index set, giving $\Theta_\rho(b)$. The partition of the integral and the sum of the cellwise bounds give $|i-\Theta_{r/3}(b)|\le Rt\,\Theta_r(b)$. Since the tent is nonnegative the right side equals $C l^\delta|\Theta_r(b)|$. [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FIdelicThetaSum.lean&view=source&end=103#L62)
