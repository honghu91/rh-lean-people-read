# Split places and avoidance of a finite set of conjugate places

### L13 IsSplitPrimeToDisc.star_ne

Suppose the place of the chosen imaginary quadratic subfield below $w$ is split and prime to the discriminant. If conjugation fixed $w$, it would fix the place below by `below_star`. But the place below is split and differs from its conjugate by `star_ne_and_prime_norm`. This contradiction shows that $w$ is split. [Conjugation commutes with taking the place below](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean#l101-below_star) · [Splitting and prime norm in the quadratic field](/proof/notes?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean#l31-issplitprimetodiscstar_ne_and_prime_norm) · [Lean source](/?file=src%2FLib%2FGaloisRep%2FMain%2FSplitPlaceCount.lean&view=source&end=14#L13)

### L16 eventually_notMem_star_notMem

The set $S$ and its conjugate are finite. Since $\ell\ne0$, only finitely many finite places have prime ideals containing its image. The complement of the union of these three finite sets is precisely where the three conditions hold, so it is cofinite. [Lean source](/?file=src%2FLib%2FGaloisRep%2FMain%2FSplitPlaceCount.lean&view=source&end=18#L16)

### L22 IsSplitPrimeToDisc.exists_place_above_ne

Let $E$ be a stably unramified CM field containing the chosen imaginary quadratic field, and let $u$ be a split place of that quadratic field prime to the discriminant. Suppose every place above $u$ is in $\{a,\bar a,b,\bar b\}$. The residue field of $u$ has prime cardinality $q$, and in the quadratic field the place and its conjugate are the two places above $q$. The allowed set of four places is conjugation-stable, so all places of $E$ above $q$ lie in that set. This also bounds the number of places over $q$ in every subfield of $E$ by four, since each such place lifts to $E$.

By $\mathrm{StablyUnram}$, the field $E$ contains a primitive $5040$th root of unity and hence the cyclotomic subfields for $m=80,63$. If $q\nmid m$, the prime $q$ is unramified in the corresponding subfield and its residue degree is the order of $q$ in $(\mathbb Z/m\mathbb Z)^\times$. Write $80=16\cdot5$. An odd $j$ satisfies $j^2\equiv1\pmod8$, so $j^4\equiv1\pmod{16}$. The unit group modulo $5$ has order $4$, so the exponent of the unit group modulo $80$ divides $4$. Write $63=9\cdot7$. Both unit groups have order $6$, so the exponent modulo $63$ divides $6$. Since the prime is unramified, the extension degree is the sum of residue degrees, at most $4\cdot4$ or $4\cdot6$, respectively. The degrees $\varphi(80)=32$ and $\varphi(63)=36$ exceed these bounds. Hence $q$ would divide both $80$ and $63$, contradicting their coprimality. [Lean source](/?file=src%2FLib%2FGaloisRep%2FMain%2FSplitPlaceCount.lean&view=source&end=37#L22)
