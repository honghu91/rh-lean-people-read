# Sums of two squares in a quadratic algebra

### L14 exists_sq_add_sq_quadraticAlgebra

Let $E$ be a number field with CM type satisfying the stable unramifiedness condition, and let $F=E^+$ be its maximal real subfield. Take $p,q,B\in F$ with $p$ totally positive. Let $S$ be a set of finite places of $E$ and put $T=S\cup\bar S$. Assume $p$ is a local unit outside $S$ and $q$ is a local unit on $T$. Put $\mu=qp-B^2$. We will prove that $p$ is a sum of two squares in the quadratic algebra $F[J]/(J^2-\mu)$. [The stable unramifiedness condition](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l231-stablyunram)

First prove the corresponding assertion in any number field $M$ with an embedding $\iota:F\hookrightarrow M$ and an element $m\in M$ satisfying $m^2=\iota(\mu)$. Use the same letters for the images in $M$ of $p,q,B$ under $\iota$. If $r^2=-1$ is solvable in $M$, then

$$
p=(p+1/4)^2+\bigl((p-1/4)/r\bigr)^2 .
$$

Otherwise $M[I]/(I^2+1)$ is a cyclic quadratic extension with norm $a+bI\mapsto a^2+b^2$. The element $p$ is nonzero and remains totally positive in $M$ because every real embedding of $M$ restricts to a real embedding of $F$. To use the Hasse norm theorem, it is enough to show at every finite place $w$ that $p$ lies in the closure in $M_w$ of the global norm values. [The Hasse norm theorem in its closure formulation](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FNormTheorems.lean#l46-hasse_norm)

In the finite adeles of $E$, take $t_w=q^{-1}$ at $w\in T$ and $t_w=p$ elsewhere, interpreting both values through the corresponding embeddings. If $T$ is empty, only the latter value occurs. This finite adele is given by $p+(q^{-1}-p)e_T$, where $e_T$ is the indicator of $T$. It is fixed by conjugation and is a unit at every place. The norm lemma for integral adeles gives $y\in\widehat{\mathcal O}_E^\times$ with $t=y\bar y$. [Indicator idempotents in the finite adeles](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean#l31-idem) · [A conjugation-invariant unit is an integral norm](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean#l91-exists_norm_eq_ô)

Fix a finite place $w$ of $M$, let $v$ be its restriction to $F$, and choose a place $u$ of $E$ above $v$. The adelic norm $N_{E/F}(y)$ becomes $y\bar y$ upon embedding into the finite adeles of $E$, with component $t_u$ at $u$. By injectivity of $F_v\hookrightarrow E_u$, this norm at $v$ equals $q^{-1}$ or $p$, according as $u\in T$ or $u\notin T$. In $F_v$ it belongs to the closure of the global norm values $N_{E/F}(x)$. [Adelic norms for CM extensions](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FCMNorms.lean#l18-finadeleincl_adelenorm_eq_mul_star) · [Closure of the norm range at a finite place](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean#l185-adelenorm_mem_closure)

Choose $i\in E$ satisfying $i^2=-1$ and $\bar i=-i$. For $x\in E$ write $T_0(x)=\operatorname{Tr}_{E/F}(x)/2$. Then

$$
N_{E/F}(x)=T_0(x)^2+T_0(ix)^2 .
$$

Expanding $T_0(x)=(x+\bar x)/2$ and $T_0(ix)=i(x-\bar x)/2$ proves the formula. The continuous map $F_v\to M_w$ therefore puts the value from the preceding step in the closure in $M_w$ of sums of two squares over $M$. If $u\notin T$ that value is already $p$. If $u\in T$ it is $q^{-1}$, and multiplication by the global norm $B^2+m^2=qp$ gives $p$. This multiplication preserves the closure of the norm range by multiplicativity and continuity. The place $w$ was arbitrary, so the Hasse norm theorem gives a representation of $p$ as a sum of two squares in $M$. [The square root $i$ of minus one in the stably unramified field](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l235-stablyunramexists_i_c%E2%82%80) · [Conjugation formulas for the trace and norm](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean#l135-trace_maximalreal_eq_add_star)

If $\mu$ is a square in $F$, take $M=F$ and send the two squares into the desired algebra by the constant embedding. If $\mu$ is not a square, take $M=F[J]/(J^2-\mu)$, which is a number field, and use $m=J$. In both cases the equality is the desired norm equation in the quadratic algebra.

[Lean source](/?file=src%2FLib%2FAdelic%2FLandherr%2FSumOfTwoSquares.lean&view=source&end=41#L14)
