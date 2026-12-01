# Finite Gauss sums for the isotropic-line term

### L20 exists_lineTerm_localDatum

Let the source and target line splittings $A,X$ both be adapted. The finite readout $\pi$ takes components at a set $S$ of split places disjoint from its conjugate, and $\chi$ is a tame character there. The large-space datum combines a real vector $v$ with the standard finite row function $\Phi_{sI'_A}$. Write $b=\operatorname{scaleIdele}$, and for a line-term parameter $x$ put $a=x/b$. We identify the real vector of the line term with the slice at $a_\infty$, the finite function with the smaller-space function $\Phi_s$, and compute the accompanying scalar. [Lean source · exact hypotheses and scalar in the local line-term formula](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLineGaussSum.lean&view=source&end=27#L16)

**Express the line term as an adapted mixed slice.** The two-line Poisson theorem also constructs the two adapted splittings. For the chosen $\beta$, the mixed parameter has $x$ in the last rank-one component and zero in all the others. The adapted mixed-slice formula gives real slice $\operatorname{lineTermReal}_\beta(a_\infty)v$ and a Fourier integral of the finite datum in the dual coordinates. The vacuum factor $\ell_\beta$ is a nonzero constant for this splitting. The slice retains the integrality condition on $a_f$ away from $S\cup\bar S$. [Adapted frames for the two line terms](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean#l194-tsum_lineterm) · [Local slice formula for adapted data](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FEquivariantCoefficients.lean#l86-mixedterm_localdatum) · [Lean source · substituting the slice parameter supported in the last component](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLineGaussSum.lean&view=source&end=52#L46)

**Factor the determinant in the integral finite frame.** Insert the target adapted frame into the index bijections for the two standard row data. This gives an integral invertible matrix $G$ with integral inverse formed by the transposed blocks of the dual target frame. Write $R$ for the inverse of the source adapted frame. The square matrix in the finite slice factors as $G D_\beta R$. The rank-one diagonal blocks of $D_\beta$ are $\pi(a_f)$ and the last integration variable $z_0$, in an order determined by $\beta$. The middle diagonal block is the matrix $Y$ formed by stacking $s$ and the smaller-space variable $y$. The remaining integration coordinates occur in strictly upper triangular blocks. Thus

$$
\det D_\beta=\pi(a_f)\det(Y)z_0 .
$$

Multiplication by $G,R$ preserves integral invertibility and changes the standard row function by the inverse determinant character $\chi(\det(RG))^{-1}$ of modulus $1$. When the integration coordinates are in the integer ring, the triangular matrix is integrally invertible exactly when the two scalar blocks are units and $Y$ is integrally invertible. The middle block then contributes $\Phi_s(y)$. The other variables contribute integer-ring indicators. The integration variable $z_0$ alone retains a nontrivial multiplicative character in the integral. [Lean source · the integral inverse and the unit-modulus change of frame](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLineGaussSum.lean&view=source&end=45#L29) · [Lean source · triangular blocks and determinant product in the two polarizations](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLineGaussSum.lean&view=source&end=59#L46)

**Compute the last Fourier integral.** All other line parameters in the finite mixed formula are zero, so each integral over the integer ring contributes $1$. The last coordinate gives

$$
\int_{\mathcal O}\chi_{\rm inv}(z_0)\,
 \psi\bigl(\pi(\bar a_f)z_0\bigr)\,dz_0 ,
$$

Here $\chi_{\rm inv}$ equals $\chi^{-1}$ on the integer units and is zero elsewhere. The local Gauss sum formula gives $\gamma_1\chi(\varpi\pi(\bar a_f))$ when $\varpi\pi(\bar a_f)$ is a unit, and zero otherwise. The value $|\gamma_1|^2$ is the reciprocal of the size of the residue ring. Absorb the unit-modulus change-of-frame character into $\gamma_1$ to obtain $\gamma$ with the same squared modulus. Thus when $a_f$ is integral away from $S\cup\bar S$ and both $\pi(a_f),\varpi\pi(\bar a_f)$ are units, the line term equals

$$
\ell_\beta\gamma\,\chi(\pi(a_f))^{-1}\chi(\varpi\pi(\bar a_f))\,
\operatorname{localDatum}\bigl(\operatorname{lineTermReal}_\beta(a_\infty)v,\Phi_s\bigr).
$$

The line term vanishes for the remaining parameters. The two triangular decompositions exchange the order of the scalar blocks and preserve their determinant product, so the same $\gamma$ works in both polarizations. [Rank-one Gauss sum for a tame character](/proof/notes?file=src%2FLib%2FWeil%2FGaussSum%2FShearInvariance.lean#l123-exists_local_gauss_sum) · [Lean source · evaluating the Gauss integral and assembling the local datum](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLineGaussSum.lean&view=source&end=59#L46)

[Lean source](/?file=src%2FLib%2FSiegelWeil%2FTower%2FLineGaussSum.lean&view=source&end=59#L20)
