# Orthonormal coordinates of the full Bessel function

### L10 BesselSystem.orthonormal

Let $W$ be the full Bessel vector and write $\mu$ for the measure on the unipotent quotient. Each product $W_i\overline{W_j}$ is integrable. Arrange their integrals into the matrix $M=\int W(y)W(y)^*\,d\mu(y)$. The phases in the unipotent action cancel in this outer product. For an element $h$ of the compact unitary group, Bessel equivariance and invariance of the quotient measure under the relevant conjugation and left translation give $\rho(h)M\rho(h)^*=M$. As $\rho$ is unitary, $M$ commutes with every $\rho(h)$. [Lean source · Derive commutation from equivariance and measure preservation](/?file=src%2FNew%2FRealPlace%2FBesselOrthonormal.lean&view=source&end=18#L8)

By irreducibility of the Bessel system, $M=cI$. Taking the trace gives $c\,\# I=\int\|W(y)\|^2\,d\mu(y)=\# I$, where the last equality is the normalization of the full function. The index set is nonempty, so $c=1$. The matrix entry at $(i,j)$ is therefore $\delta_{ij}$. [Lean source · Identify the scalar by irreducibility and the trace](/?file=src%2FNew%2FRealPlace%2FBesselOrthonormal.lean&view=source&end=26#L15) · [Irreducibility and normalization of the Bessel system](/proof/notes?file=src%2FNew%2FFilling%2FBesselSystem.lean#l85-iscutpair)

[Lean source](/?file=src%2FNew%2FRealPlace%2FBesselOrthonormal.lean&view=source&end=26#L10)
