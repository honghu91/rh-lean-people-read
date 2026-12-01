# Measure, cell charts, and polar coordinates at the complex place

Write $k=|\kappa|$. Let $X_0$ be the positive-definite part and $z$ the unit basis vector in the final negative direction. The space left at the last hyperbolic stage is $X_0\oplus\mathbb C z$.

### L19 exists_unitary_mulVec_eq

Suppose $\omega,v$ have equal squared norm for the standard Hermitian form. If $\omega=0$, positive definiteness gives $v=0$ and the identity works. Otherwise the map between their spans taking $\omega$ to $v$ is an isometry. Witt's extension theorem extends it to a unitary transformation of the whole space. [Lean source · Treat the zero vector and extend the isometry of lines](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean&view=source&end=21#L19)

### L28 complexPlace

Take complex conjugation as involution, $\tau=1/2$, and skew unit $\delta=\mathrm i/2$. Push real Lebesgue measure forward by $a\mapsto \mathrm i a$ to measure the skew elements. Since $\tau\delta^{-1}(\mathrm i a)+\mathrm i b=a+\mathrm i b$, the product of the two real Lebesgue measures maps to Lebesgue measure on the complex plane. The absolute real Jacobian of a complex linear matrix is $|\det M|^2$, so the pushforward factor for its action is $|\det M|^{-2}$ and the modulus is $\operatorname{md}(z)=|z|^2$. The singleton $\{0\}$ has measure zero. The locally integrable function $|z|^{-1}$ has square equal to the reciprocal modulus at every unit. [Data required of a local place](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean#l21-place) · [Lean source · Real and imaginary coordinates, modulus and local integrability](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean&view=source&end=42#L27)

For the additive character take $\psi(z)=\exp(z-\bar z)$. Additivity of the exponent gives the character law, and its imaginary values give unit modulus for the character. To check the Plancherel condition take $G(v)=\exp(-|v|^2)$. The Gaussian integral with kernel $\psi(\bar v z)$ yields Fourier transform $\pi e^{-|z|^2}$. The integral of its modulus is $\pi^2$, so take $c=\pi^2$. [Lean source · Fourier integral of the Gaussian kernel](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean&view=source&end=42#L29)

### L46 complexBasis

Choose a positive-definite basis vector $x_{k_0}$. The vectors $(1+\mathrm i)(x_{k_0}+z)/2$ and $(1+\mathrm i)(x_{k_0}-z)/2$ form a hyperbolic pair. Both are isotropic and their cross pairing is $1$. The other $x_i$ stay orthonormal and orthogonal to the pair. The count is $2+(k-1)=k+1$ coordinates, and the modulus of the old Hermitian determinant is $1$. This verifies the basis conditions for the stage. [Lean source · Construct the basis and compute its Gram matrix](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean&view=source&end=49#L44)

### L53 measurePreserving_normSq_sphereDensity

Assume $k=|\kappa|>0$. The map $\omega\mapsto \|\omega\|^2$ is measurable. For $a>0$ the inverse image of $(-\infty,a)$ is the Euclidean ball of radius $\sqrt a$, of volume $\pi^k a^k/k!$. The measure $\pi^k r^{k-1}\,dr/(k-1)!$ on $(0,\infty)$ has the same mass on that half-line. For $a\le0$ both masses vanish. The half-lines form a generating pi system for the Borel sigma algebra and contain an increasing exhaustion of finite mass, so the measures agree. [Lean source · Compare ball volumes with radial integrals on a generating family](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean&view=source&end=67#L51)

### L69 lintegral_eq_polar

Let $g$ be nonnegative and measurable. Lebesgue measure is invariant under the unitary group, so Tonelli allows us to average $g(\omega)$ as $\int_{U(k)}g(h\omega)\,dh$, with $dh$ Haar probability. The group acts transitively on each sphere and can send $\omega$ to $\sqrt r\,e_{k_0}$ of the same norm. Right invariance of Haar measure makes this average depend only on $r=\|\omega\|^2$, with value $\int g(h\sqrt r\,e_{k_0})\,dh$. The pushforward formula for squared radius gives

$$
\int_{\mathbb C^k}g(\omega)\,d\omega
=\int_0^\infty \frac{\pi^k r^{k-1}}{(k-1)!}
\int_{U(k)}g(h\sqrt r\,e_{k_0})\,dh\,dr .
$$

[Lean source · Average over the unitary group and change to squared radius](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean&view=source&end=77#L69)

### L81 cellChart

At the last stage $l=\varrho$ with $c\ne0$, set $a=c/\min(1,|c|)$, so $|a|\ge1$. Use the following matrix on the plane $(x_{k_0},z)$.

$$
\begin{pmatrix}\bar a & \sqrt{|a|^2-1}\\
-\sqrt{|a|^2-1} & -a\end{pmatrix},
$$

Use the identity on the other directions. The two columns have squared norms $1,-1$ for $\operatorname{diag}(1,-1)$, and their cross pairing is zero. Thus the matrix preserves the form. For the other cases use the single-stage Weyl element of stage $l$. [Lean source · Use the two-dimensional matrix at the last stage and the Weyl element in the other branch](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean&view=source&end=86#L79)

### L90 cellDensity

For $l<\varrho$ use density $|c|^{2(k-1)+4(\varrho-l)}$ in coordinate $c$. At the last stage the density is $2\pi^k\max(|c|^2-1,0)^{k-1}/(k-1)!$, obtained from the sphere density of the positive-definite part. [Lean source · Define the coordinate densities](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean&view=source&end=91#L88)

### L97 cellLaw

Weight Lebesgue measure on the complex plane by the density for stage $l$, then push it forward to the group by $c\mapsto\operatorname{cellChart}_l(c)^{-1}$. This defines the cell-coordinate distribution of that stage. [Lean source · Push forward the weighted measure by the inverse chart](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean&view=source&end=97#L95)

### L99 cellChart_mem

The two-dimensional matrix at the last stage acts only in $X_0\oplus\mathbb C z$, so it fixes all earlier stages and belongs to $H_\varrho$. In the other branch the single-stage Weyl matrix acts only in the local space of its stage, placing it in $H_l$. [Lean source · Check membership of each branch in the stage subgroup](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean&view=source&end=100#L99)

### L102 embedH_mem_floorGroup

The embedded compact unitary group acts only on $X_0$ and fixes the remaining basis vectors. Its image therefore lies in $H_\varrho$. [Lean source · Check the matrix action of the compact unitary embedding](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean&view=source#L102)

### L104 measurable_cellChart

The two branches use measurable scalar operations to form the entries and the branch condition is measurable. The Borel structure on the unitary group comes from matrix space, so the group-valued map is measurable. [Lean source · Check measurability of both matrix branches](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean&view=source&end=105#L104)

### L107 measurable_cellDensity

The two densities are compositions of absolute value, positive part and powers, which are measurable. For fixed $l$ the function selects the appropriate density according to whether the stage is last. Thus the density is measurable. [Lean source · Expand the two measurable densities](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean&view=source&end=108#L107)

### L112 realFrameGram_cellChart

If $|c|>1$, the definition has $a=c$. The final diagonal entry of the two-dimensional matrix is $-c$. Pairing with the negative vector $z$ changes the sign, giving $c$ for the final diagonal entry of the frame Gram matrix. [Lean source · Read off the final frame pairing](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean&view=source&end=113#L112)

### L117 cartan_decomposition

Suppose $\sigma\in H_\varrho$ has last frame diagonal entry $c$ with $|c|>1$. The $z$ coordinate of $\sigma z$ is $-c$. Because $\sigma$ preserves the form, we get squared norm $|c|^2-1$ for its component in $X_0$. The vector $v(c)z$ for the cell representative $v(c)$ has the same $z$ coordinate and length of its positive-definite component. Choose $k\in U(X_0)$ carrying that component to the one for the given vector. Then $(kv(c))^{-1}\sigma$ fixes $z$ and belongs to $H_\varrho$. Its stabilizer there is the embedded $U(X_0)$, so write that element as $k'$, obtaining $\sigma=kv(c)k'$. [Lean source · Match one vector, then identify the stabilizer](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean&view=source&end=126#L115)

### L131 map_orbitPoint_cellLaw_top

Assume $k>1$. Write a vector of $X_0\oplus\mathbb C z$ as $(u,c)$ with Hermitian square $\|u\|^2-|c|^2$. For fixed $c$ use polar coordinates on the positive-definite part, then replace squared radius by $\Gamma=\|u\|^2-|c|^2$. The candidate measure on a fiber at $\Gamma$ is the pushforward under the following map.

$$
(c,h)\longmapsto\bigl(\sqrt{\Gamma+|c|^2}\,h e_{k_0},\,c\bigr)
$$

The density is $\operatorname{sphereDensity}_k(\max(\Gamma+|c|^2,0))$ and $h$ has Haar probability. The factor of one half in polar coordinates is accounted for by the change of skew coordinate $\Gamma=2\operatorname{Im}(\beta)$. Since $k>1$ the density tends continuously to zero when the squared radius reaches zero. For a compactly supported test function, $c$ ranges over a compact set and $h$ over a compact group. Integration over the fiber is therefore finite and varies continuously with $\Gamma$. Uniqueness of the continuous disintegration of quadric measures identifies this with the prescribed fiber measure. [Uniqueness of the quadric measures](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean#l189-placeisdisintegrationunique) · [Lean source · Construct the continuous fiber measures by polar coordinates](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean&view=source&end=155#L131)

The top fiber has $\Gamma=-1$. For $|c|>1$ take $\sigma=v(c)^{-1}h$. The positive-definite component of $\sigma^{-1}z=h^{-1}v(c)z$ has length $\sqrt{|c|^2-1}$, and its $z$ coordinate is $-c$. Inverting $h$ and negating $c$ preserve their respective measures and give the stated fiber parametrization and density. The density is zero on $|c|\le1$. Hence pushing forward the convolution of the cell law and the compact unitary factor by the orbit map yields the top quadric measure. [Lean source · Compare the parametrizations at $\Gamma=-1$](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean&view=source&end=145#L140)

### L157 Probability measure under the compact unitary embedding

The compact unitary group carries Haar probability and the embedding is measurable. The pushforward retains total mass $1$. [Lean source · Push forward the probability measure](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FComplexPlace.lean&view=source&end=158#L157)
