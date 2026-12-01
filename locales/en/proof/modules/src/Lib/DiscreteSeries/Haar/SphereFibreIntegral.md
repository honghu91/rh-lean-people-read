# Integrating a row and a column in Cayley coordinates

Fix the complementary block and integrate the free coordinates in one row and column. A Schur complement reduces the integral to one real variable and one complex vector, giving exactly the area factor of a unit sphere in complex space. [Proof · The coordinate decomposition for one row and column](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FHaarColumnChart.lean#l27-skewofreal_skewcolumnequiv)

Both scalar integrals used below come from the Gaussian-normalized formula for inverse powers. [Proof · Compute inverse-power integrals using the Gamma integral](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean#l75-lintegral_inv_add_rpow)

### L13 lintegral_cayleyDensity_skewColumnEquiv

Let $N\ge1$ and fix the complementary real coordinate block $\eta$. Denote the row and column coordinates by $(t,w)\in\mathbb R\times\mathbb C^{N-1}$, and write $B=I-S(\eta)/2$. The preceding block decomposition gives

$$
D=I-S/2=
\begin{pmatrix}
1-it/2&w^*/2\\
-w/2&B
\end{pmatrix}.
$$

The Hermitian part of $B$ is $I$, so it is invertible. The Schur complement gives

$$
\det D=\det B\left(1-\frac{it}{2}+\frac14w^*B^{-1}w\right).
$$

Since $B+B^*=2I$, we have

$$
\frac{B^{-1}+B^{-*}}{2}= B^{-*}B^{-1}.
$$

The real part of the factor in parentheses is therefore $1+\|B^{-1}w/2\|^2$. [Lean source · Reduce the block determinant to a scalar factor for one column](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FSphereFibreIntegral.lean&view=source&end=33#L26)

Set $z=B^{-1}w/2$ and $s=t/2-\Im(w^*B^{-1}w)/4$. For fixed $w$ we have $dt=2\,ds$. The complex-vector change of variables gives $dw=2^{2(N-1)}|\det B|^2\,dz$. The row and column integral of the density $|\det D|^{-2N}$ becomes

$$
|\det B|^{-2(N-1)}\,2^{2N-1}
\int_{\mathbb C^{N-1}}\int_{\mathbb R}
\bigl((1+\|z\|^2)^2+s^2\bigr)^{-N}\,ds\,dz .
$$

All integrands are nonnegative, so the changes of variables and Tonelli's theorem apply in this order. [Lean source · Change complex linear coordinates, then integrate the power on the real line](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FSphereFibreIntegral.lean&view=source&end=25#L16)

For fixed $z$, use $s=(1+\|z\|^2)v$. The real-line integral becomes

$$
(1+\|z\|^2)^{1-2N}\frac{\sqrt\pi\,\Gamma(N-\tfrac12)}{\Gamma(N)}.
$$

The radial beta integral over the complex vector space is

$$
\int_{\mathbb C^{N-1}}(1+\|z\|^2)^{1-2N}\,dz
=\pi^{N-1}\frac{\Gamma(N)}{\Gamma(2N-1)} .
$$

For $N=1$ the complex vector space is zero-dimensional, and both sides of the second formula equal one. The Gamma duplication formula reduces the product of the two integrals times $2^{2N-1}$ to $2\pi^N/\Gamma(N)=2\pi^N/(N-1)!$. The fiber integral is therefore the sphere area times $|\det B|^{-2(N-1)}$, which is the Cayley density in size one less. Divide both sides by the sphere area and the specified $a>0$ to get the stated normalization. [Lean source · Simplify the constant using the radial integral and Gamma duplication](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FSphereFibreIntegral.lean&view=source&end=35#L20)

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FHaar%2FSphereFibreIntegral.lean&view=source&end=35#L13)
