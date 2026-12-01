# Mathematical notes on `DataExist.lean`

Source file `src/New/Data/DataExist.lean`

Declarations identified: 3.

See the Lean context at the end for file-level parameters and notation.

> Set-up for this proof: records of the data and parameters of this proof, names for its objects.
> 
> Known result: Behrend's construction for several equations at once. Here all ratios up to a given
> bound are avoided at once, in a coset of a cyclic group seen through a homomorphism, with the
> explicit count of points on a sphere. Source: Shapira, Behrend-type constructions for sets of linear
> equations, Acta Arith. 2006, Thm 1 (after Behrend, PNAS 32, 1946).
> 
> This file: Admissible data exist for large x; Behrend sets and class-group pigeonhole as inputs.

## `exists_three_term_free`

> Behrend: let φ : G → H map commutative groups, L > 0, (LM)ⁿ ≤ ord φ(g). Some finite T ⊆
> {cgᵉ} has |T| ≥ Mⁿ/(nM²), and σ, σy, σz ∈ T, φ(y)ʲ = φ(z)ⁱ, 0 < i < j ≤ L force φ(y) = 1.
> 
> Known result: Behrend's construction for several equations at once.

**Lemma**

For any parameter $G$, $H$, parameter of type $G \mathbin{\text{→*}} H$ $\varphi$, parameter $c$, $g$, natural number $n$, $M$, $L$, assuming $G$ is a commutative group and $H$ is a commutative group and $0$ is less than $L$ (denoted by $\mathord{\text{hL}}$) and $\left(L \cdot M\right)^{n}$ is less than or equal to $\mathord{\text{orderOf}}\left(\varphi\left(g\right)\right)$ (denoted by $h$), There exists parameter $T$ such that (For any parameter $\sigma$, if $\sigma$ belongs to $T$, then There exists parameter $e$ such that $\sigma$ equals $c \cdot g^{e}$) and ($\left(\frac{M^{n}}{n \cdot M^{2}} : \mathbb{R}\right)$ is less than or equal to $\#T$ and (For any parameter $i$, $j$, if $i$ lies strictly between $0$ and $j$ and $j$ is less than or equal to $L$, then For any parameter $\sigma$, if $\sigma$ belongs to $T$, then For any parameter $\tau$, if $\tau$ belongs to $T$, then For any parameter $\rho$, if $\rho$ belongs to $T$ and $\varphi\left(\frac{\tau}{\sigma}\right)^{j}$ equals $\varphi\left(\frac{\rho}{\sigma}\right)^{i}$, then $\varphi\left(\frac{\tau}{\sigma}\right)$ equals $1$)).

$$
\begin{gathered}
\forall\, G, H,\; \left[\mathord{\text{CommGroup}}\left(G\right)\right],\; \left[\mathord{\text{CommGroup}}\left(H\right)\right],\; \varphi : G \mathbin{\text{→*}} H,\; c, g,\; n, M, L\in \mathbb{N},\; \mathord{\text{hL}} : 0 < L,\; h : \left(L \cdot M\right)^{n} \le \mathord{\text{orderOf}}\left(\varphi\left(g\right)\right), \\
\exists\, T,\quad \left(\forall\, \sigma,\quad \sigma \in T \Longrightarrow \left(\exists\, e,\quad \sigma = c \cdot g^{e}\right)\right) \land \left(\frac{M^{n}}{n \cdot M^{2}} : \mathbb{R}\right) \le \#T \land \left(\forall\, i, j,\quad 0 < i \Longrightarrow i < j \Longrightarrow j \le L \Longrightarrow \left(\forall\, \sigma,\quad \sigma \in T \Longrightarrow \left(\forall\, \tau,\quad \tau \in T \Longrightarrow \left(\forall\, \rho,\quad \rho \in T \Longrightarrow \varphi\left(\frac{\tau}{\sigma}\right)^{j} = \varphi\left(\frac{\rho}{\sigma}\right)^{i} \Longrightarrow \varphi\left(\frac{\tau}{\sigma}\right) = 1\right)\right)\right)\right)
\end{gathered}
$$

**Lean declaration (line 20)**

```lean
lemma exists_three_term_free {G H} [CommGroup G] [CommGroup H] (φ : G →* H) c g (n M L : ℕ)
    (hL : 0 < L) (h : (L * M) ^ n ≤ orderOf (φ g)) : ∃ T, (∀ σ ∈ T, ∃ e, σ = c * g ^ e) ∧
    (M ^ n / (n * M ^ 2) : ℝ) ≤ #T ∧ ∀ i j, 0 < i → i < j → j ≤ L → ∀ σ ∈ T, ∀ τ ∈ T, ∀ ρ ∈ T, φ
    (τ / σ) ^ j = φ (ρ / σ) ^ i → φ (τ / σ) = 1
```

## `exists_mul_principal`

> Pigeonhole in the class group: among h + 1 pairs of prime ideals (I_i, J_i) of a number
> field of class number h, with every I_i J_i principal, there are i ≠ j with I_i J_j
> principal.

**Lemma**

For any parameter $K$, parameter of type $\mathord{\text{Fin}}\left(\mathord{\text{classNumber}}\left(K\right) + 1\right) \to \mathord{\text{FinPlace}}\left(K\right)$ $I$, $J$, parameter of type $\forall\, i,\quad \left(I\left(i\right).1 \cdot J\left(i\right).1\right).\mathord{\text{IsPrincipal}}$ $H$, assuming $K$ is a field and an instance of $\mathord{\text{NumberField}}\left(K\right)$ is available, There exists parameter $i$, $j$ such that $i$ does not equal $j$ and $\left(I\left(i\right).1 \cdot J\left(j\right).1\right).\mathord{\text{IsPrincipal}}$ holds.

$$
\begin{gathered}
\forall\, K,\; \left[\mathord{\text{Field}}\left(K\right)\right],\; \left[\mathord{\text{NumberField}}\left(K\right)\right],\; I, J : \mathord{\text{Fin}}\left(\mathord{\text{classNumber}}\left(K\right) + 1\right) \to \mathord{\text{FinPlace}}\left(K\right),\; H : \forall\, i,\quad \left(I\left(i\right).1 \cdot J\left(i\right).1\right).\mathord{\text{IsPrincipal}}, \\
\exists\, i, j,\quad i \ne j \land \left(I\left(i\right).1 \cdot J\left(j\right).1\right).\mathord{\text{IsPrincipal}}
\end{gathered}
$$

**Lean declaration (line 41)**

```lean
lemma exists_mul_principal {K} [Field K] [NumberField K] {I J : Fin (classNumber K + 1) → FinPlace
  K} (H : ∀ i, ((I i).1 * (J i).1).IsPrincipal) : ∃ i j, i ≠ j ∧ ((I i).1 * (J j).1).IsPrincipal
```

## `exists_data`

> Let 0 < ε < 1/100. For all large x there are admissible data with scale x, log x₁ = x^{ε/6}
> ≥ (10⁶ log x)², log log b = ε log x, and at least 3^c 2^s / log b thick places.

**Lemma**

For any parameter $P$, real number $\varepsilon$, assuming $0$ is less than $\frac{\varepsilon}{6}$ (denoted by $\mathord{\text{e0}}$) and $\varepsilon$ is less than $\frac{1}{100}$ (denoted by $\mathord{\text{e1}}$), For any parameter $\mathord{\text{ᶠ}}$, $x$, $\mathord{\text{in}}$, $\mathord{\text{atTop}}$, There exists parameter of type $\mathord{\text{Data}}\left(P\right)$ $D$ such that $\mathord{\text{D.x}}$ equals $x$ and ($\mathord{\text{log}}\left(\mathord{\text{D.x₁}}\right)$ equals $x^{\frac{\varepsilon}{6}}$ and ($\left(1\left(\mathord{\text{e6}}\right) \cdot \mathord{\text{log}}\left(x\right)\right)^{2}$ is less than or equal to $\mathord{\text{log}}\left(\mathord{\text{D.x₁}}\right)$ and ($\mathord{\text{log}}\left(\mathord{\text{log}}\left(\mathord{\text{D.b}}\right)\right)$ equals $\varepsilon \cdot \mathord{\text{log}}\left(x\right)$ and $\frac{\mathord{\text{towerDeg}}\left(\mathord{\text{D.s}}\right)}{\mathord{\text{log}}\left(\mathord{\text{D.b}}\right)}$ is less than or equal to $\#\mathord{\text{D.thick}}$))).

$$
\begin{gathered}
\forall\, P,\; \varepsilon\in \mathbb{R},\; \mathord{\text{e0}} : 0 < \frac{\varepsilon}{6},\; \mathord{\text{e1}} : \varepsilon < \frac{1}{100}, \\
\forall\, \mathord{\text{ᶠ}}, x, \mathord{\text{in}}, \mathord{\text{atTop}}, \\
\exists\, D : \mathord{\text{Data}}\left(P\right),\quad \mathord{\text{D.x}} = x \land \mathord{\text{log}}\left(\mathord{\text{D.x₁}}\right) = x^{\frac{\varepsilon}{6}} \land \left(1\left(\mathord{\text{e6}}\right) \cdot \mathord{\text{log}}\left(x\right)\right)^{2} \le \mathord{\text{log}}\left(\mathord{\text{D.x₁}}\right) \land \mathord{\text{log}}\left(\mathord{\text{log}}\left(\mathord{\text{D.b}}\right)\right) = \varepsilon \cdot \mathord{\text{log}}\left(x\right) \land \frac{\mathord{\text{towerDeg}}\left(\mathord{\text{D.s}}\right)}{\mathord{\text{log}}\left(\mathord{\text{D.b}}\right)} \le \#\mathord{\text{D.thick}}
\end{gathered}
$$

**Lean declaration (line 49)**

```lean
lemma exists_data P {ε : ℝ} (e0 : 0 < ε / 6) (e1 : ε < 1 / 100) : ∀ᶠ x in atTop, ∃ D : Data P,
    D.x = x ∧ log D.x₁ = x ^ (ε / 6) ∧ (1e6 * log x) ^ 2 ≤ log D.x₁ ∧
    log (log D.b) = ε * log x ∧ towerDeg D.s / log D.b ≤ #D.thick
```

## Lean context

```lean
open Finset Behrend Real Filter NumberField ClassGroup NeZero QuadField
```
