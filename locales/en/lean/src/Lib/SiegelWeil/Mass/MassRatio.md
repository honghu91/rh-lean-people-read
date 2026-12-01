# Mathematical notes on `MassRatio.lean`

Source file `src/Lib/SiegelWeil/Mass/MassRatio.lean`

Declarations identified: 1.

See the Lean context at the end for file-level parameters and notation.

> Known result: Mass formula for unimodular hermitian lattices, ratio of consecutive masses. This
> file gives only the ratio of consecutive masses in large rank, up to an explicit error uniform among
> CM fields with enough roots of unity (so unramified over the real subfield), a splitting character
> and a self-dual rank-one lattice. The proof uses Siegel's formula for vectors of norm one and a
> Gauss sum bound. Source: W. T. Gan, J. Hanke, J.-K. Yu, On an exact mass formula of Shimura, Duke
> Math. J. 107 (2001); M. Kirschmer, Definite quadratic and hermitian forms with small class number
> (2016), 4.2.7, 4.2.9.
> 
> This file: Ratio of consecutive masses of unimodular hermitian lattices, explicit error uniform in
> field.

## `abs_log_mass_ratio_sub_le`

> For a CM field E with Weil data, f infinite places and root discriminant rd: if 8f ≤ 2^u and
> j ≥ 4u + 12, then log(mass_{j+1} / mass_j) differs from f·log(rd^{j+1/2} j! / (2π)^{j+1}) by
> at most 2/2^u.
> 
> Known result: Mass formula for unimodular hermitian lattices: ratio of consecutive masses.

**Lemma**

For any parameter $E$, parameter $j$, $u$, assuming an instance of $\mathord{\text{Field}}.\{\text{0}\}\left(E\right)$ is available and an instance of $\mathord{\text{CMType}}\left(E\right)$ is available and an instance of $\mathord{\text{WeilData}}\left(E\right)$ is available and $8 \cdot \mathord{\text{numInfPlaces}}\left(E\right)$ is less than or equal to $2^{u}$ (denoted by $\mathord{\text{hu}}$) and $4 \cdot u + 12$ is less than or equal to $j$ (denoted by $\mathord{\text{hj}}$), $\left\lvert \mathord{\text{log}}\left(\mathord{\text{mass}}\left(E, j + 1\right)\right) - \mathord{\text{log}}\left(\mathord{\text{mass}}\left(E, j\right)\right) - \mathord{\text{numInfPlaces}}\left(E\right) \cdot \left(\left(j + \frac{1}{2}\right) \cdot \mathord{\text{log}}\left(\mathord{\text{rootDiscr}}\left(E\right)\right) + \mathord{\text{log}}\left(\mathord{\text{j.factorial}}\right) - \left(j + 1\right) \cdot \mathord{\text{log}}\left(2 \cdot \pi\right)\right) \right\rvert$ is less than or equal to $\frac{2}{2^{u}}$.

$$
\begin{gathered}
\forall\, E,\; \left[\mathord{\text{Field}}.\{\text{0}\}\left(E\right)\right],\; \left[\mathord{\text{CMType}}\left(E\right)\right],\; \left[\mathord{\text{WeilData}}\left(E\right)\right],\; j, u,\; \mathord{\text{hu}} : 8 \cdot \mathord{\text{numInfPlaces}}\left(E\right) \le 2^{u},\; \mathord{\text{hj}} : 4 \cdot u + 12 \le j, \\
\left\lvert \mathord{\text{log}}\left(\mathord{\text{mass}}\left(E, j + 1\right)\right) - \mathord{\text{log}}\left(\mathord{\text{mass}}\left(E, j\right)\right) - \mathord{\text{numInfPlaces}}\left(E\right) \cdot \left(\left(j + \frac{1}{2}\right) \cdot \mathord{\text{log}}\left(\mathord{\text{rootDiscr}}\left(E\right)\right) + \mathord{\text{log}}\left(\mathord{\text{j.factorial}}\right) - \left(j + 1\right) \cdot \mathord{\text{log}}\left(2 \cdot \pi\right)\right) \right\rvert \le \frac{2}{2^{u}}
\end{gathered}
$$

**Lean declaration (line 21)**

```lean
lemma abs_log_mass_ratio_sub_le E [Field.{0} E] [CMType E] [WeilData E] j u (hu : 8 * numInfPlaces
  E ≤ 2 ^ u) (hj : 4 * u + 12 ≤ j) : |log (mass E (j + 1)) - log (mass E j) - numInfPlaces E *
  ((j + 1 / 2) * log (rootDiscr E) + log j.factorial - (j + 1) * log (2 * π))| ≤ 2 / 2 ^ u
```

## Lean context

```lean
open NumberField Real MeasureTheory Set stdLattice Matrix
```
