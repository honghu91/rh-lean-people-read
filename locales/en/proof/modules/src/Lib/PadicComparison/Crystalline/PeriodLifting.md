# Divided-power bases, Koszul exactness, and lifting period coefficients

### L20 exists_preEnvelope_basis

Let $B$ be a $p$-torsion-free, $p$-adically complete ring, let $T$ be an algebra with $B$-basis $u_a v^n$, and let $t\in B$. Define a $B$-linear map $F$ on $T$ sending each basis vector to $u_a z^n$. Expanding by the coefficients of $(t-X)^n$ shows that applying $F$ again replaces $z=t-v$ by $v$. Thus $F$ is an involution and gives a new basis of $T$. Put $y_n=z^n\otimes (n!)^{-1}$, which belongs to the divided-power envelope and satisfies $n!y_n=z^n$.

Given a finite linear relation among the $u_a y_n$, send it into $T\otimes_{\mathbb Z}\mathbb Q$. Apply the $(a,n)$ coordinate for the new basis and multiply by $n!$. The original coefficient is zero in $B\otimes_{\mathbb Z}\mathbb Q$, hence zero because $B$ has no integer torsion. For spanning, it suffices to multiply each basis element of $T$ by a finite product of divided-power generators. Replace the basis element by $u_a z^n=n!u_a y_n$ to reduce to multiplying $u_a y_n$ by the generators. Then absorb the divided powers one by one using $y_n y_m=\binom{n+m}{n}y_{n+m}$. This formula follows from the factorials in the rational tensor algebra. The family is therefore independent and spanning. [Lean source](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FPeriodLifting.lean&view=source&end=39#L20)

### L45 koszulExact_pd_line

Let $B\to E$ be a map of $p$-torsion-free, $p$-adically complete $A$-algebras. Suppose $E$ has topological $B$-basis $u_a y_n$ with $u_0=1$, $t\in B$, $v\in E^\times$, and $n!y_n=(t-v)^n$. Set $z=t-v$. Suppose $q=p^3d$ is invertible in the scalar extension ring $K$, and $\gamma$ is a $B$-algebra endomorphism with $\gamma(v)=(1+q)v$. For each $a\ne0$, our hypotheses give $\eta_a,c_a$ satisfying $\gamma(u_a)=(1+\eta_a)u_a$ and $q=p\eta_a c_a$. We will prove exactness of $0\to K\otimes_A B\to K\otimes_A E\xrightarrow{\gamma-1}K\otimes_A E\to0$. Since $\gamma(z)=z-qv$, choose a polynomial satisfying the following identity. [The divided-power ideal](/proof/notes?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineTests.lean#l15-pdideal)
\[
 (n+1)!\,P(X)=(z+pX)^{n+1},\qquad P(X)\in E[X].
\]
This polynomial exists because $z,p$ have divided powers, so $z+pX$ lies in the divided-power ideal of the polynomial ring. Cancel $(n+1)!$ using integer torsion-freeness to get $P(0)=y_{n+1}$, $P'(0)=p y_n$, and $P(-p^2dv)=\gamma(y_{n+1})$. Expand the last value at zero. The remainder of order two contains the factor $p^4d^2v^2$, giving some $w_n$ such that
\[
 \gamma(y_{n+1})-y_{n+1}=-qv(y_n+p w_n).
\]

As $j$ induces a bijection on completions, specifying values on the topological basis $e_{a,n}=u_a y_n$ determines a unique linear map into a complete target. Let $\kappa:E\to B$ take the $(0,0)$ coordinate and let $m:B\to E$ be the structure map. Since $u_0=y_0=1$, we have $\kappa m=1$, and $\gamma m=m$ since the endomorphism fixes the scalars. Set $S(e_{0,n})=-y_{n+1}$ and, for $a\ne0$, set $S(e_{a,n})=p c_a v e_{a,n}$. Write $D_0=0$ and $D_{n+1}=y_n+p w_n$. Define
\[
 \begin{aligned}
 W(e_{0,n})&=-w_n,\\
 W(e_{a,n})&=-c_a\gamma(u_a)(y_n-\gamma(v)D_n)\quad(a\ne0).
 \end{aligned}
\]
On the $a=0$ basis vectors the expansion gives $(\gamma-1)S=qv(1-pW)$. On the $a\ne0$ basis vectors, substitute $\gamma(y_n)=y_n-qvD_n$ and $\gamma(v)=(1+q)v$, and use $p c_a\eta_a=q$ to get the same identity. The degree-zero case is included by $D_0=0$.

Define $G(e_{a,n})=-\eta_a e_{a,n}$ for $a\ne0$, $G(e_{0,n})=-q((n+1)y_n-t y_{n-1})$ for $n\ge1$, and $G(e_{0,0})=-q$. Then $SG=m(qt\kappa)-qv$. For $a\ne0$ this uses $p c_a\eta_a=q$. For $a=0,n\ge1$ it uses $(t-v)y_n=(n+1)y_{n+1}$, obtained by multiplying by $n!$, applying the divided-power identities, and cancelling. At $(0,0)$ both sides are $q(t-v)$. Verification on the topological basis proves both operator identities.

The map $1-pW$ is invertible. If it kills $x$, then the sequence $W^n x$ satisfies $W^n x=pW^{n+1}x$ for all indices, and injectivity of the shift-difference map from derived completeness gives $x=0$. Surjectivity follows by successive lifting modulo $p$ using $x=(1-pW)x+pWx$. After base change to $K$, multiplication by $q$ and by $v$ are invertible, so both $(\gamma-1)S$ and $qv$ are bijective. The splitting $\kappa m=1$ shows that $m$ is injective and its image is fixed by $\gamma$. For any fixed point $x$, write $x=qv y$. Then $SGy=m(qt\kappa y)-x$ is fixed as well. Injectivity of $(\gamma-1)S$ gives $Gy=0$, hence $x=m(qt\kappa y)$. Finally, surjectivity of $(\gamma-1)S$ implies surjectivity of $\gamma-1$. This proves exactness. [Lean source](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FPeriodLifting.lean&view=source&end=85#L45)

### L95 CoeffCompBij.periodAlg_of_almostCoeff

Write $P(b)=(S\otimes_{A_{\inf}}W(\mathfrak m))\otimes_{A_{\inf}}W(b)$, where $W(\mathfrak m)$ is the Witt maximal ideal, and let $Q$ denote $p$-adic completion. The first Witt coordinate reduces $W(\mathfrak m)$ to $\mathfrak m$ modulo $p$. Teichmüller lifts give surjectivity, and the Witt reduction theorem and the coordinatewise ideal condition give kernel $pW(\mathfrak m)$. Apply the first Witt coordinate to both Witt factors of $P(b)$ and rearrange the tensor factors to obtain the natural map to $b\otimes_{\mathcal O^\flat}(\mathcal O^\flat\otimes_{A_{\inf}} S)\otimes_{\mathcal O^\flat}\mathfrak m$. The surjection $A_{\inf}\to\mathcal O^\flat$ gives the scalar compatibility used here. Since $p$ kills the target, extend the map to $Q(P(b))$ by evaluating at the first quotient.

For perfect $b$, the map $W(b)\to b$ is reduction modulo $p$. The map $W(\mathfrak m)\to\mathfrak m$ becomes bijective after tensoring with $b$, which is killed by $p$. Thus the natural map out of $P(b)$ is reduction modulo $p$. The first quotient evaluation of the completion is onto with kernel $pQ(P(b))$, so the extension is reduction as well. Regularity in the period-ring pair and the torsion-freeness conditions on the test algebras on both sides allow successive application of isSMulRegular_tensor_of_flat_mod, isSMulRegular_tensor_witt, and isSMulRegular_completion. Thus $p$ acts regularly on the completed coefficients. Multiplication by $p$ and reduction give objectwise short exact sequences on both sides, and coefficient comparison commutes with reduction. All cohomology groups with the completed coefficients are derived complete. Apply CoeffCompBij.of_mod to lift the comparison for almost coefficients to $Q(P(b))$. [Reduction gives a short exact sequence](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l94-modshortexact_of_isreductionmod) · [Lifting a cohomology comparison from the reduction to completed coefficients](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l109-comparisonisbijectiveof_mod)

Use the flat base-change property of $N$ and the given bijective base-change maps for $N'$ to transfer the comparison to $K\otimes_S Q(P(b))$. The inclusion of $W(\mathfrak m)$ into $A_{\inf}$ has a map in the reverse direction by multiplication by $\tau$, which lands in $W(\mathfrak m)$. After tensoring, completing, and extending scalars, both composites are still multiplication by $\tau$. This is invertible over $K$, so the natural transformation induced by inclusion is objectwise bijective. The given isomorphism moduleCompletionIso identifies module completion with the underlying module of algebra completion, giving a natural isomorphism to the required period coefficients. It commutes with $\beta$, so isBijective_iff_of_coeff_iso transfers bijectivity to the required comparison. [Lean source](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FPeriodLifting.lean&view=source&end=145#L95)
