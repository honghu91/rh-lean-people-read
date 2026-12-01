# Exchanging the two groups of a Weil dual pair by the adjoint

Write $\epsilon_V,\epsilon_W$ for the standard forms of $V,W$ and $n_V,n_W$ for their ranks. Let $V'$ have signs opposite to those of $V$. Choose an integral finite unit $c$ with $\bar c c=-1$, and set $u=(1,c\alpha/\bar\alpha)$, where $\alpha$ is the finite-model scale. [Idele for the coordinate change](#l18-flipidele)

## Coordinate change and the Weil representation

### L18 flipIdele

Given an integral finite idele unit $c$ and a sign $t\in\{1,-1\}$, take the full idele whose archimedean components all equal $t$ and whose finite component is $c\alpha/\bar\alpha$, with $\alpha$ the finite-model scale. All factors are invertible, so this gives a unit of the full adele ring. [Lean source · Combining the archimedean sign and finite scale into an idele](/?file=src%2FLib%2FWeil%2FDualPair%2FFlip.lean&view=source&end=19#L16)

### L26 flipCoords

In adelic coordinates, take the conjugate transpose and then multiply each coordinate by its sign and finite scale. At the archimedean places the signs on the transposed coordinates combine with conjugation to preserve the real Heisenberg pairing. The Gaussian is preserved because the coordinates are permuted and multiplied by scalars of modulus one. In normalized finite coordinates the change is $B(x)=c\bar x^{\mathsf t}$. Both $B$ and its inverse preserve the integral lattice, since the finite unit and conjugation preserve the ring of integers. The pairing satisfies

$$
\overline{B(y)}\mathbin{\cdot}B(x)
=-\overline{\bar y\mathbin{\cdot}x}.
$$

Taking $x=y$ negates the norm form. The finite additive character is preserved by $\psi_0(-\bar z)=\psi_0(z)$. On returning to the original adelic scale $\alpha$, conjugation has changed the scale to $\bar\alpha$, hence the multiplier $\alpha/\bar\alpha$ in the adelic coordinates. These verifications give the conditions on the vacuum, Heisenberg pairing, and integral lattice for the coordinate equivalence. [Conditions for the coordinate equivalence](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean#l24-std) · [Value of the finite additive character under conjugation](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteHeisenberg.lean#l39-psi%E2%82%80_star) · [Lean source · Compatibility of the real, finite, and adelic coordinates](/?file=src%2FLib%2FWeil%2FDualPair%2FFlip.lean&view=source&end=34#L24)

### L39 flipCoords_apply

For an adelic matrix $X$ in $\operatorname{Hom}(W,V')$, the coordinate change takes the conjugate $\bar X_{ji}$ of the entry $X_{ji}$ and multiplies it by the sign of coordinate $i$ of $W$, the sign of coordinate $j$ of $V$, and $u$. In matrix form this is

$$
\phi(X)=u\,\epsilon_W X^*\epsilon_V .
$$

[Lean source · Entrywise identity and matrix expression](/?file=src%2FLib%2FWeil%2FDualPair%2FFlip.lean&view=source&end=40#L36)

### L45 flipCoords_map_omega

Let $g\in U(V)(\mathbb A)$ and $h\in U(W)(\mathbb A)$. With the same matrix for the sign-reversed group of $V'$, the action on the exchanged matrix space is $X\mapsto gXh^{-1}$. The unitary identities $\epsilon_W(h^{-1})^*=h\epsilon_W$ and $g^*\epsilon_V=\epsilon_Vg^{-1}$ give

$$
\phi(gXh^{-1})
=u\,\epsilon_W(h^{-1})^*X^*g^*\epsilon_V
=h\,\phi(X)\,g^{-1}.
$$

Thus the coordinate map goes from the exchanged matrix space to the original one and intertwines the group actions. Pulling data back along it transports the original Weil operator to the exchanged space. To compute the multiplier, use compatibility of the finite multiplier of the saturating matrix with transposition and reindexing. At the archimedean places the corresponding principal minors retain their determinants under the same operations. The remaining change is given by the Weil multiplier formula for inversion and sign reversal. From $\det(h\,\cdot\,g^{-1})=(\det h)^{n_V}(\det g)^{-n_W}$, the pulled-back original Weil operator equals the exchanged Weil operator times $\upsilon(\det g)^{n_W}\upsilon(\det h)^{-n_V}$. [Pullback of the Weil operator along a coordinate map](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean#l80-std%CF%89_map) · [Sign reversal and the Weil multiplier](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean#l200-weilmultiplier_neg) · [Lean source · Intertwining the actions, finite transpose, and real principal minors](/?file=src%2FLib%2FWeil%2FDualPair%2FFlip.lean&view=source&end=56#L42)

### L60 flipSpace

Replace the rational Hermitian matrix $J_V$ by $-J_V$ and multiply the frame by $\bar u$, using the fixed unit of norm $-1$ from the construction. At infinity $u=1$, so every sign of the new form is reversed. At the finite places $\bar u u=-1$ cancels the sign in front of $J_V$ and keeps the finite standard form equal to the identity. The new frame satisfies the Gram identity of the constructed space. [Lean source · Opposite-sign space and its frame's Gram identity](/?file=src%2FLib%2FWeil%2FDualPair%2FFlip.lean&view=source&end=63#L58)

## Theta functionals and polynomials

### L68 exists_pairTheta_flip

Suppose the new target frame $x_{V'}$ satisfies $x_{V'} l=\bar u x_V$. To compare the theta functionals, first check the rational lattice. Send a rational matrix $Y$ of the original space to its adjoint for the rational forms, given by

$$
Y\longmapsto J_V^{-1} Y^* J_W
$$

The resulting matrix in the exchanged space is rational because both Hermitian forms are defined over $E$. More explicitly, let $Z=x_W^{-1}Yx_V$ be the original standard coordinates. The frame relation $x_{V'}l=\bar u x_V$ and L39 give $x_{V'}l\phi^{-1}(Z)x_W^{-1}=x_V\epsilon_V Z^*\epsilon_W x_W^{-1}$. The two Gram identities reduce the right side to $J_V^{-1}Y^*J_W$. Thus applying $\phi^{-1}$ followed by $(1,l)$ sends the original rational lattice in standard coordinates to the exchanged rational lattice. By uniqueness of the vacuum-normalized theta functional, the two functionals differ by a constant $z_0$ of modulus $1$. [Theta functionals under a coordinate change preserving the rational lattice](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairSumNegation.lean#l115-stdexists_theta_omega_map) · [Lean source · The rational lattice and frame under the adjoint](/?file=src%2FLib%2FWeil%2FDualPair%2FFlip.lean&view=source&end=75#L65)

Use the Weil intertwining formula above to transport the action of $(g,h)$ to the exchanged pair. Multiplying by the character factors of the original kernel gives the new characters $b^{-1}\upsilon^{n_W}$ and $a^{-1}\upsilon^{n_V}$, with $\upsilon$ restricted to the one-dimensional unitary group. The additional action $(1,l)$ contributes the constant $(b^{-1}\upsilon^{n_W})(\det l)$. Dividing this value by $z_0$ gives the constant in the exchange identity. It has modulus $1$ and is independent of the datum, the two group variables, and $a$. [Lean source · Combining the character factors to obtain a unit-modulus constant](/?file=src%2FLib%2FWeil%2FDualPair%2FFlip.lean&view=source&end=79#L76)

[Lean source](/?file=src%2FLib%2FWeil%2FDualPair%2FFlip.lean&view=source&end=79#L68)

### L83 flipPoly

For given signs $t,s$ define a substitution in complex polynomials. It sends $X_{\tau,i,j}$ to $(-t_j)s_i X_{\tau,j,i}$. It retains the archimedean embedding index $\tau$ and the coefficients, while transposing the matrix indices and multiplying by the indicated sign. By the universal property of the polynomial ring, the values on the variables extend uniquely to a complex algebra homomorphism. [Lean source · Signed transpose of each variable](/?file=src%2FLib%2FWeil%2FDualPair%2FFlip.lean&view=source&end=84#L81)

### L86 realMap_flipCoords_polyVector

A polynomial Fock vector is given by evaluation of the polynomial in holomorphic coordinates times the Gaussian. Pullback preserves the Gaussian. Let $t'=-t$ be the new target signature. By the definitions of the two holomorphic coordinate systems, pullback sends $X_{\tau,i,j}$ to $(-t'_j)s_i X_{\tau,j,i}=t_js_i X_{\tau,j,i}$. In each coordinate the old sign and the new sign are opposite. Hence the conjugation from changing holomorphic coordinate systems cancels the conjugation in the coordinate map, leaving the indicated real sign. Polynomial evaluation respects addition and multiplication, so the variable identity extends to each $P$. Its Fock vector is sent to that of $\operatorname{flipPoly}(t',s)(P)$. [Holomorphic coordinates by sign](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean#l40-holcoord_eq) · [Lean source · Signed substitution and equality of Fock vectors](/?file=src%2FLib%2FWeil%2FDualPair%2FFlip.lean&view=source&end=89#L81)
