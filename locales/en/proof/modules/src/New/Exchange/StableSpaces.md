# Generating all partner data from a standard datum

The space $P$ consists of finite-place data and is stable under translations by the local general linear group. First average the translates of a standard datum over a compact group. A finite Fourier sum then constructs a standard datum using vanishing of the specified coefficients.

### L15 IntegralFrame.exists_stdRowDatum_eq_stdDatum

The column frame $[K,I,L]$ and the row blocks of its inverse are integral. Stack the fixed row block $L'$ and the variable row block $X$ to form a square matrix and multiply it by the frame on the right. Since $L'K=L'I=0$ and $L'L=I$, a row permutation puts the product in block triangular form. Its determinant is $\det(X[K,I])$ times a fixed integral unit. Thus the integral invertibility tests agree, and the inverse tame character values differ by a fixed scalar of absolute value $1$. Factoring out that scalar identifies the standard row datum with the standard datum of the specified frame. [Block identities for an integral frame](/proof/notes?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean#l147-integralframeblocks_spec "Starts at the first subsection for these definitions or lemmas") · [Lean source · Compare the two row data](/?file=src%2FNew%2FExchange%2FStableSpaces.lean&view=source&end=21#L15)

### L29 partner_mem_of_stdColDatum

Let $P$ be a $\mathrm{GL}_n(F)$-stable subspace of Schwartz–Bruhat functions containing $p(y)=r(y)\Psi_s(y)$, where $s$ is integral, $r$ takes natural-number values, and $\Psi_s$ is the standard column datum. Suppose there is an integral matrix $x$ with $sx=I$ and $r(x)>0$. We show that every locally constant column datum $\Psi$ with a partner belongs to $P$.

Passing from an integral partner pair to a local matching pair shows that $\Psi$ is compactly supported and locally constant. Thus there is a power $t=\varpi^c$ such that translation by any integral matrix times $t$ preserves it. Set

$$
d=t^{-1}\big(I-(1-t)xs\big).
$$

Since $sx=I$, the map $d$ acts as the identity on the image of $x$ and by $t^{-1}$ on $\ker s$. It is invertible and $dx=x$. Let $K=\mathrm{GL}_n(\mathcal O)$. If $p(dky)\ne0$, then $Z=dky$ is integral and $m=sZ$ is integrally invertible. Using $d^{-1}=tI+(1-t)xs$ gives

$$
y=k^{-1}x m+t k^{-1}(Z-xm).
$$

Hence $y$ is integral. Also $sd=s$, so $sky=m$. The integral left inverse $m^{-1}sk$ shows that $y$ is primitive. Small-translation invariance and the right-action formula for a column datum with a partner give $\Psi(y)=\chi(\det m)^{-1}\Psi(k^{-1}x)$. On the other hand $p(Z)=r(Z)\chi(\det m)^{-1}$ has modulus $r(Z)$. Thus for all $k,y$,

$$
\Psi(k^{-1}x)p(dky)=|p(dky)|\Psi(y).
$$

[Compact support and local constancy of integral partner data](/proof/notes?file=src%2FNew%2FExchange%2FPartnersMatch.lean#l14-ispartnermem_matchingpairs) · [Lean source · Relate the character values using small translations and $d$](/?file=src%2FNew%2FExchange%2FStableSpaces.lean&view=source&end=51#L29)

Integrate over $K$. If $\Psi(y)\ne0$, both $y,x$ are primitive integral column matrices, and $K$ acts transitively on such matrices. Haar invariance gives $\int_K|p(dky)|\,dk=\int_K|p(dkx)|\,dk=:A$. At $k=1$, we have $p(dx)=p(x)\ne0$. Local constancy makes the nonnegative integrand positive on an open set of positive Haar measure, so $A>0$. When $\Psi(y)=0$, both sides of the pointwise identity vanish. The integral therefore equals $A\Psi(y)$ in all cases. Each vector on the left is a scalar multiple of a translate of $p$, hence lies in $P$. The vector depends locally constantly on the compact group parameter, so its integral is a finite linear combination in $P$. Divide by $A$ to obtain $\Psi\in P$. [Integrate a locally constant family on a compact group](/proof/notes?file=src%2FLib%2FGeneral%2FTopology%2FLocalDefs.lean#l37-integral_mem_of_islocallyconstant) · [Lean source · A nonzero average in the stable subspace](/?file=src%2FNew%2FExchange%2FStableSpaces.lean&view=source&end=50#L37)

### L57 IntegralFrame.partner_mem_of_unimodular_vanishing

Put $s=K'$ and write the shear datum as $S_z(y)=\Psi_s(y+Lzsy)$. Assume all $S_z$ lie in $M$ and that any element of $M$ annihilated by every specified linear coefficient $\Lambda$ lies in the stable space $P$. The specified coefficients satisfy $\Lambda(S_z)=\psi(\operatorname{tr}(Tz))\Lambda(S_0)$ and satisfy $\Lambda(S_0)=0$ whenever $T$ is primitive. The conductor of $\psi$ is $\mathcal O$.

Take the residue ring $R=\mathcal O/\varpi\mathcal O$ and write $\eta$ for the character inducing $\chi^{-1}$ on integral units and extended by zero on nonunits. Choose matrix lifts $r\mapsto\widetilde r$ taking $I$ to $I$. Form

$$
U=\sum_{r\in\operatorname{Mat}_b(R)}\eta(\det r) S_{\varpi^{-1}\widetilde r}\in M.
$$

Suppose $\Lambda(S_0)\ne0$. Integral shears preserve $S_0$. Taking an integral shear supported in a single matrix entry gives $\psi(T_{ij}a)=1$ for every $a\in\mathcal O$, so all entries of $T$ are integral. If $\overline T$ is invertible, then $T$ is primitive and the assumption gives $\Lambda(S_0)=0$. If $\overline T$ is singular, $\Lambda(U)$ is $\Lambda(S_0)$ times the matrix Gauss sum of the determinant character at that frequency. Its Fourier transform is supported on invertible matrices, so the sum vanishes. If the initial coefficient vanishes, so does its value on every shear by the character relation. Thus every specified coefficient annihilates $U$, giving $U\in P$. [Support of the matrix Gauss sum](/proof/notes?file=src%2FLib%2FWeil%2FGaussSum%2FLocalHomUnit.lean#l73-matrix_gauss_sum) · [Lean source · Construct the finite sum and show that the coefficients vanish](/?file=src%2FNew%2FExchange%2FStableSpaces.lean&view=source&end=80#L57)

Translate $U$ by the scalar $-\varpi^{-1}$ to obtain $p(y)=U(-\varpi^{-1}y)\in P$. For any nonzero summand set $Z=-\varpi^{-1}y-\varpi^{-2}L\widetilde r sy$ and $m=sZ=-\varpi^{-1}sy$, using $sL=0$. Then $Z$ is integral, $m$ and $r$ are invertible in their respective rings, and $y=L\widetilde r m-\varpi Z$. Thus $y$ is integral and $L'y$ reduces to $r\overline m$. The character coefficient $\eta(\det r)\chi(\det m)^{-1}$ equals $\chi(\det L'y)^{-1}$. Hence $p(y)$ is $\Psi_{L'}(y)$ times the natural-number count of nonzero summands. Take $x=L-\varpi K$, for which $L'x=I$. At this point $r=I$ gives $Z=K$ and $m=I$, so this term is nonzero. The generation lemma for standard column data now gives $\Psi\in P$. [Generate partner data from a standard column datum](/proof/notes?file=src%2FNew%2FExchange%2FStableSpaces.lean#l29-partner_mem_of_stdcoldatum) · [Lean source · Translate the finite sum and count its nonzero terms](/?file=src%2FNew%2FExchange%2FStableSpaces.lean&view=source&end=88#L68)

[Lean source](/?file=src%2FNew%2FExchange%2FStableSpaces.lean&view=source&end=88#L57)
