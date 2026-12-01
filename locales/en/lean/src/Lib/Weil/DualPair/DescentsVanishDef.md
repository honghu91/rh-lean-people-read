# Mathematical notes on `DescentsVanishDef.lean`

Source file `src/Lib/Weil/DualPair/DescentsVanishDef.lean`

Declarations identified: 1.

> A step of the proof of: Theta kernels of unitary dual pairs: functoriality, seesaw, growth,
> rapid decay.
> 
> This file: Predicate: all theta descents with data vacuum at given places vanish.

## `DescentsVanish`

> All descents g ↦ ∫θ(ω_{a,1}(g,h)f)Y(h)dh of Y from U(V) to U(W) vanish, for data f that are
> the vacuum at the places of S ∪ S̄.

**Definition of the proposition**

For any parameter $E$, $n$, $m$, parameter $s$, $t$, parameter of type $\mathord{\text{Space}}\left(E, n, s\right)$ $W$, parameter of type $\mathord{\text{Space}}\left(E, m, t\right)$ $V$, parameter $a$, $S$, $Y$, assuming $E$ is a field and an instance of $\mathord{\text{CMType}}\left(E\right)$ is available and an instance of $\mathord{\text{WeilData}}\left(E\right)$ is available and $n$ is a finite type and $m$ is a finite type, For any parameter $f$, if $\mathord{\text{Space.projOn}}\left(\mathord{\text{\_}}, S, f\right)$ equals $f$, then $\mathord{\text{Space.lift}}\left(\mathord{\text{pairThetaKer}}\left(W, V, a, 1\right).\mathord{\text{swap}}, f, Y\right)$ equals $0$.

$$
\begin{gathered}
\forall\, E, n, m,\; \left[\mathord{\text{Field}}\left(E\right)\right],\; \left[\mathord{\text{CMType}}\left(E\right)\right],\; \left[\mathord{\text{WeilData}}\left(E\right)\right],\; \left[\mathord{\text{Fintype}}\left(n\right)\right],\; \left[\mathord{\text{Fintype}}\left(m\right)\right],\; s, t,\; W : \mathord{\text{Space}}\left(E, n, s\right),\; V : \mathord{\text{Space}}\left(E, m, t\right),\; a, S, Y, \\
\forall\, f, \\
\mathord{\text{Space.projOn}}\left(\mathord{\text{\_}}, S, f\right) = f\;\Longrightarrow \\
\mathord{\text{Space.lift}}\left(\mathord{\text{pairThetaKer}}\left(W, V, a, 1\right).\mathord{\text{swap}}, f, Y\right) = 0
\end{gathered}
$$

**Lean declaration (line 11)**

```lean
def DescentsVanish {E n m} [Field E] [CMType E] [WeilData E] [Fintype n] [Fintype m] {s t} (W :
  Space E n s) (V : Space E m t) a S Y := ∀ f, Space.projOn _ S f = f →
  Space.lift (pairThetaKer W V a 1).swap f Y = 0
```
