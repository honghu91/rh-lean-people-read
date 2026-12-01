# A crude class number bound for number fields

## Counting representatives of small norm

### L10 classNumber_le

**Proposition.** For a number field $F/\mathbb Q$ of degree $n$ and discriminant $\Delta_F$, the class number satisfies $h_F\le(2^n|\Delta_F|)^{n+1}$.

**Proof.** Put $B=2^n|\Delta_F|$. Minkowski's ideal class bound gives a nonzero integral ideal representative $I$ in every class with

$$
N(I)\le\frac{n!}{n^n}\left(\frac4\pi\right)^{r_2}\sqrt{|\Delta_F|}\le B.
$$

The last inequality uses $n!\le n^n$, $r_2\le n$, $4/\pi\le2$, and $\sqrt{|\Delta_F|}\le|\Delta_F|$ since the discriminant is a nonzero integer. [Lean source · Choose class representatives and simplify Minkowski's bound](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FClassNumberBound.lean&view=source&end=24#L17)

Let $m=N(I)$. The additive group $\mathcal O_F/I$ has order $m$ and is therefore annihilated by $m$. Thus $m\in I$. Use the two-generator lemma for a Dedekind ring with the specified nonzero element $m$ as the first generator to write $I=(m,a)$. Only the residue class of the second generator in $\mathcal O_F/(m)$ matters. Every class is therefore represented by $1\le m\le B$ and a residue class modulo $(m)$. The ring $\mathcal O_F$ is a free abelian group of rank $n$, so $\mathcal O_F/(m)$ has $m^n$ elements. The class number is at most $\sum_{m=1}^B m^n\le B\cdot B^n=B^{n+1}$. [Lean source · Use two generators and count the domain of the surjection onto ideal classes](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FClassNumberBound.lean&view=source&end=21#L10)

[Lean source](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FClassNumberBound.lean&view=source&end=24#L10)
