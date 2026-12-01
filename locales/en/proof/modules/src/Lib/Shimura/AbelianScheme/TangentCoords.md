# Square-zero extensions and tangent coordinates of group schemes

### L21 exists_isAffineOpen_landsIn

Take the image in $X$ of the closed point of $\operatorname{Spec}B$ and choose an affine open neighborhood of it. Every point of the spectrum of a local ring is a generalization of the closed point, so the whole spectrum maps into this open. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source&end=22#L21)

### L25 IsSqZeroExt

Require $\psi$ to be surjective and the product of any two elements killed by $\psi$ to be zero. Equivalently, its kernel has square zero. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source&end=26#L25)

### L29 IsInfinitesimal

Pull $y$ back along $\operatorname{Spec}(\psi)$ to the test ring after reduction. Require the resulting group-valued point to be the zero section. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source#L29)

### L33 tangentCoords

The tangent coordinate of index $i$ is the value of the regular section $z_i$ at $y$ minus its value at the zero section over the same base point. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source#L33)

### L37 IsEtaleChart

Take a square-zero surjection $\psi:C\to D$ and a $C$-valued base point $t$. Suppose a $D$-valued point $x$ lands in $V$ and lies over the reduction of $t$, and that $l_i\in C$ maps under $\psi$ to $z_i(x)$. Require a unique $C$-valued point over $t$ reducing to $x$ along $\psi$ with values $l_i$ on the $z_i$. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source&end=39#L37)

### L42 sqZeroReduction

Use the first projection from the trivial square-zero extension $R\oplus M$ to $R$ and take the corresponding map on spectra. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source#L42)

### L44 isSqZeroExt_fstHom

The first projection is onto because $r$ lifts to $(r,0)$. Kernel elements have the form $(0,m)$, and the product of two such elements in a trivial square-zero extension vanishes. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source#L44)

### L48 IsLieChart

Require $V,z$ to be an étale chart of the structure morphism. For every base point $t$ obtained from $s$ by a ring map $\phi$, the zero point must land in $V$. Over every square-zero extension, tangent coordinates on points reducing to zero must turn the action of $a$ into multiplication by the base change of $m(a)$, and turn addition of two infinitesimal points into addition of their coordinate vectors. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source&end=52#L48)

### L56 HasSignature

Require vectors $X,\xi$ and an index $k$ with $X_k$ a unit, such that $X$ is an eigenvector of every $m(a)$ with eigenvalue $\rho(a)$ and $m(b)-\rho(b')I=X\xi^{\mathsf T}$. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source&end=57#L56)

### L62 IsSqZeroExt.surjective

The surjection $\psi$ identifies the target with the quotient by its kernel. This kernel has square zero and so is contained in every prime ideal. The quotient spectrum is homeomorphic to the original spectrum. In particular $\operatorname{Spec}(\psi)$ is surjective. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source&end=64#L62)

### L66 IsSqZeroExt.landsIn_of_comp

Every point of the source spectrum has a preimage under $\operatorname{Spec}(\psi)$. If the composite lands in $V$, evaluating it at a preimage shows that the original map lands in $V$ as well. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source&end=67#L66)

### L72 exists_isEtaleChart

Smoothness of relative dimension $d$ gives affine opens $V$ about $x$ and $U$ on the base, with an étale chart ring map $g:\Gamma(U)[X_i]\to\Gamma(V)$ on $d$ polynomial variables. Put $z_i=g(X_i)$. In a lifting problem the square-zero map on spectra is surjective, so the base point $t$ also lands in $U$ if its reduction lands in $U$. The base point and the existing point on the chart give $\sigma:\Gamma(U)\to C$ and $\xi:\Gamma(V)\to D$ respectively.

The base map $\sigma$ and coordinate values $l_i$ make $C$ an algebra over the polynomial ring by mapping coefficients via $\sigma$ and variables to $l_i$. The compatibility condition makes $\xi$ compatible with this action after reduction by $\psi$. Formal smoothness of $g$ along the surjection $\psi$ with square-zero kernel lifts $\xi$ to a polynomial-algebra homomorphism $\rho:\Gamma(V)\to C$, giving the desired point. Any other lift lands in $V$ since its reduction lands in $V$, and has the same polynomial algebra structure. Formal unramifiedness gives equality of the two lifts. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source&end=89#L72)

### L91 tangentCoords_zero

Every tangent coordinate of the zero point is the difference of a section value and itself, so the vector is zero. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source#L91)

### L96 HasSignature.of_points

Suppose the maps $\sigma_n$ have jointly zero kernel and the signature holds after every specialization. Put $q=m(b)-\rho(b')I$. For each $\sigma_n$ we have $\sigma_n(q)=X\xi^{\mathsf T}$, and the eigenvector equation for $m(b)$ gives $\sigma_n(q)X=\sigma_n(\rho(b)-\rho(b'))X$. Applying the outer product to $X$ also gives $\operatorname{tr}(\sigma_n(q))X$. Cancel at the unit coordinate of $X$ to obtain the trace identity. In the specialization the columns of $q$ also satisfy the eigenvector equation for each $m(a)$, and all two-by-two minors vanish. The jointly zero kernel lifts the trace, column and minor identities to $B$.

Let $C$ be local and suppose $\phi(\rho(b)-\rho(b'))$ is a unit. The trace identity makes the trace of $\phi(q)$ a unit, so some diagonal entry $u=\phi(q_{kk})$ is a unit. Take $X$ to be column $k$ and $\xi^{\mathsf T}$ to be row $k$ divided by $u$, giving $X_k=u$. The column equations give the required eigenvector property. The two-by-two minor identities mapped by $\phi$ give $\phi(q_{ij})=X_i\xi_j$, proving the required signature. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source&end=108#L96)

### L114 IsInfinitesimal.smul

Reduction commutes with scalar action, so if $y$ reduces to zero then $c y$ reduces to $c0=0$. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source#L114)

### L120 IsInfinitesimal.precomp

The equality of ring maps $\chi\phi=\psi\kappa$ gives a commutative square on spectra. Reducing $a\gg y$ amounts to reducing $y$ along $\psi$ and then changing base by $\kappa$. This pulls back the zero point. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source&end=121#L120)

### L128 IsEtaleChart.existsUnique_tangentCoords_eq

Use unique lifting in the étale chart, taking the pullback of the zero point to $D$ as the reduction. Over $C$ prescribe the value $z_k(0)+l_k$ for $z_k$. Because $\psi(l_k)=0$ and evaluation of sections is natural, these are lifts of the correct $D$-values. The conditions on the lifted point are exactly that it reduce to zero and that its coordinate differences equal $l$. The lift is unique. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source&end=131#L128)

### L134 IsEtaleChart.tangentCoords_comp

The point $y$ reduces to zero, and the square-zero map on spectra is surjective. Hence $y$ lands in the chart $V$ containing the zero point, as does its pullback along $a$. The regular section value pulls back along $a$ by applying $\chi$, and zero pulls back to zero. Evaluate both terms by naturality and use that $\chi$ preserves subtraction. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source&end=136#L134)

### L138 IsEtaleChart.map_tangentCoords_eq_zero

In tangentCoords_comp take the reduction map induced by $\psi$. Its reduced point is zero by the infinitesimal condition, so the $\psi$-images of the coordinates are those of the zero point, namely $0$. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source&end=139#L138)

### L141 IsEtaleChart.eq_zero_of_tangentCoords

Take all-zero coordinates in existsUnique_tangentCoords_eq. The point $y$ and zero have the same reduction and the same tangent coordinates, so uniqueness identifies them. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source&end=142#L141)

### L148 exists_isLieChart

At the closed point of the zero section over $s$, choose étale coordinates $z$ and chart $V$. As $B$ is local, the entire zero section over $\operatorname{Spec}B$ lands in $V$, and the zero section also lands in $V$ after every base change.

Construct two infinitesimal points $Y_1,Y_2$ over the trivial square-zero extension $B\oplus B^{2g}$. By existsUnique_tangentCoords_eq, give their $g$ coordinates the standard basis vectors of the first and second halves respectively. For each $c\in O$, the coordinates of $c(Y_1+Y_2)$ lie in the square-zero kernel. Take the coefficients in $B^{2g}$ of each coordinate to obtain a family of linear forms.

For any map $B\to C$, extension $\psi:C\to C'$ and infinitesimal points $y_1,y_2$, tangentCoords_comp and map_tangentCoords_eq_zero place the two coordinate vectors in $\ker\psi$ and give compatibility with base change. Mapping the standard basis vectors of $B^{2g}$ to these entries gives a $B$-algebra homomorphism $B\oplus B^{2g}\to C$ since the kernel has square zero. The pullbacks of $Y_1,Y_2$ reduce to zero and have the prescribed coordinates. By uniqueness they are $y_1,y_2$. Hence the tangent coordinates of $c(y_1+y_2)$ are obtained by evaluating the linear forms on the two coordinate vectors.

Take $y_2=0$. The first-half coefficients give the rows of $m(c)$ and hence the scalar action formula. For $c=1$, test each half separately by setting the other point to zero. The two halves are the two coordinate vectors, so the formula gives addition of coordinates. The construction works for any $B\to C$ and further base change, giving all the conditions of IsLieChart. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source&end=173#L148)

### L178 IsInfinitesimal.nsmul_injective_and_eq_zero

Pull the chart of exists_isLieChart back to $C$ along $a$. By induction on $m$ using the addition formula, $my$ remains infinitesimal and has coordinates $(m:C)\,dz(y)$. If $(m:C)$ is invertible and $my=0$, cancel the unit to get $dz(y)=0$. The lemma eq_zero_of_tangentCoords gives $y=0$. If $(m:C)=0$ then $dz(my)=0$, and the same criterion gives $my=0$. [Lean source](/?file=src%2FLib%2FShimura%2FAbelianScheme%2FTangentCoords.lean&view=source&end=185#L178)
