# Mathematical notes on `SuccessiveApprox.lean`

Source file `src/Lib/General/Algebra/SuccessiveApprox.lean`

Declarations identified: 4.
Declarations shown in the original Lean: 2.

See the Lean context at the end for file-level parameters and notation.

> General lemmas of commutative and general algebra (textbook or folklore).
> 
> This file: Successive approximation in adically complete modules; extracting the largest power of an
> element.

## `Instance 1`

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 13)**

```lean
instance [IsHausdorff (.span {π}) N] : Fact (shiftDiff N π).Injective := ⟨fun x y h ↦ funext
  (.span {π}) fun k m ↦ by induction k generalizing m <;> simp_all [Submodule.Quotient.eq,
  ← smul_sub, pow_succ', mul_smul, sub_eq_sub_iff_sub_eq_sub.1 congr($h m), smul_mem_smul]⟩
```

## `Instance 2`

This declaration is shown in the original Lean. Expected ), found {.

**Lean declaration (line 17)**

```lean
instance [IsAdicComplete (.span {π}) N] : Fact (shiftDiff N π).Surjective := ⟨fun y ↦
  (map_surjective_of_mkQ_comp_surjective (f := 1 - π • .funLeft _ _ .succ) (Quot.ind (⟨·,
  SModEq.sub_mem.2 (by simp [smul_mem_smul])⟩)) (of (.span {π}) _ y)).imp'
  ((ofLinearEquiv ..).symm ∘ ·.pi _ _) ((mk_surjective _ _).forall.2 fun x h ↦
  funext (of_injective (.span {π}) _ <| by simpa [shiftDiff] using! congr(pi _ _ $h ·)))⟩
```

## `mem_range_of_approx`

> Successive approximation: let `shiftDiff` be surjective for π on N and injective for π' on M,
> and f: N → M additive with f(πn) = π'f(n). If a set S ⊂ M lies in f(N) + π'S, then S lies in
> f(N).

**Lemma**

For any parameter of type $N \mathbin{\text{→+}} M$ $f$, type $X$, parameter of type $X \to M$ $g$, parameter $x$, assuming an instance of $\mathord{\text{Fact}}\left(\mathord{\text{shiftDiff}}\left(N, \pi\right).\mathord{\text{Surjective}}\right)$ is available and an instance of $\mathord{\text{Fact}}\left(\mathord{\text{shiftDiff}}\left(M, \mathord{\text{π'}}\right).\mathord{\text{Injective}}\right)$ is available and For any parameter $n$, $f\left(\pi \cdot n\right)$ equals $\mathord{\text{π'}} \cdot f\left(n\right)$ (denoted by $\mathord{\text{hf}}$) and For any parameter $x$, There exists parameter $n$, $y$ such that $g\left(x\right)$ equals $f\left(n\right) + \mathord{\text{π'}} \cdot g\left(y\right)$ (denoted by $h$), There exists parameter $n$ such that $f\left(n\right)$ equals $g\left(x\right)$.

$$
\begin{gathered}
\forall\, \left[s : \mathord{\text{Fact}}\left(\mathord{\text{shiftDiff}}\left(N, \pi\right).\mathord{\text{Surjective}}\right)\right],\; \left[i : \mathord{\text{Fact}}\left(\mathord{\text{shiftDiff}}\left(M, \mathord{\text{π'}}\right).\mathord{\text{Injective}}\right)\right],\; f : N \mathbin{\text{→+}} M,\; \mathord{\text{hf}} : \forall\, n,\quad f\left(\pi \cdot n\right) = \mathord{\text{π'}} \cdot f\left(n\right),\; X : \mathord{\text{Type*}},\; g : X \to M,\; h : \forall\, x,\quad \exists\, n, y,\quad g\left(x\right) = f\left(n\right) + \mathord{\text{π'}} \cdot g\left(y\right),\; x, \\
\exists\, n,\quad f\left(n\right) = g\left(x\right)
\end{gathered}
$$

**Lean declaration (line 26)**

```lean
lemma mem_range_of_approx [s : Fact (shiftDiff N π).Surjective]
    [i : Fact (shiftDiff M π').Injective] (f : N →+ M) (hf : ∀ n, f (π • n) = π' • f n)
    {X : Type*} (g : X → M) (h : ∀ x, ∃ n y, g x = f n + π' • g y) x : ∃ n, f n = g x
```

## `exists_eq_pow_mul_of_not_forall_dvd`

**Lemma**

For any parameter of type $R$ $\pi$, $x$, assuming it is not the case that (For any parameter $n$, $\pi^{n}$ divides $x$) (denoted by $h$), There exists parameter $n$, $c$ such that $x$ equals $\pi^{n} \cdot c$ and it is not the case that $\pi$ divides $c$.

$$
\begin{gathered}
\forall\, \pi, x : R,\; h : \neg \left(\forall\, n,\quad \pi^{n} \mid x\right), \\
\exists\, n, c,\quad x = \pi^{n} \cdot c \land \neg \pi \mid c
\end{gathered}
$$

**Lean declaration (line 33)**

```lean
lemma exists_eq_pow_mul_of_not_forall_dvd (π x : R) (h : ¬∀ n, π ^ n ∣ x) : ∃ n c, x = π ^ n * c ∧
  ¬π ∣ c
```

## Lean context

```lean
open IsHausdorff AdicCompletion Submodule

variable {R R' N M} [CommRing R] [CommRing R'] [AddCommGroup N] [Module R N] [AddCommGroup M]
  [Module R' M] {π : R} {π' : R'}
```
