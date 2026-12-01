# Hecke polynomial transfer at a split place

Let $w$ be split with residue field $k_w$ and $q=|k_w|$. Let $n,m$ be the source and target ranks, with $m=n+h$. For a finite-field subspace $U$, put

$$
c_X(U)=(-X)^{\dim U}q^{\binom{\dim U}{2}},
\qquad T_q(d,X)=\prod_{a=0}^{d-1}(1-q^aX).
$$

The $q$-binomial identity gives $\sum_{U\le W}c_X(U)=T_q(\dim W,X)$. [The $q$-binomial identity over a finite field](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean#l38-q_binomial_submodule) · [Hecke coefficients and the $q$-binomial identity](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean#l32-heckepolycoeff "Starts at the first subsection for these definitions or lemmas")

Integrality for a basic double coset is expressed by inclusion in a residue kernel. The spherical expansion uses these kernels to index cosets. [Integrality and the residue kernel](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean#l109-v_mul_inv_le_one_iff) · [Spherical Hecke sum](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean#l181-heckegl_eq_sum)

## Estimates and the spherical expansion

### L16 maximum_principle

Suppose $u$ is bounded above, $A=\sum_i|a_i|<\ell$, and $\ell u(g)\le\sum_i|a_i|u(r(g,i))$. For a nonempty domain put $M=\sup_g u(g)$. Then $\ell u(g)\le A M$ for each $g$. Since $\ell>A\ge0$, taking the supremum gives $\ell M\le A M$. Thus $M\le0$ and every $u(g)\le0$. The assertion on an empty domain is vacuous. [Lean source · Taking the supremum and using the strict coefficient bound](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean&view=source&end=19#L14)

### L26 FinPlace.q_eq_sqrt_sq

The residue cardinality $q_w$ is a nonnegative integer. The real identity $(\sqrt{q_w})^2=q_w$ remains true after embedding into the complex numbers. [Lean source · Using the square of a nonnegative real square root](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean&view=source#L26)

### L28 CharUnramifiedAt.apply_locFullIdele

A Hecke character unramified at $w$ has value $1$ on local units. Write a nonzero $x$ as $\pi_w^{v_w(x)}u$. Its local idele value is the uniformizer value raised to the power $v_w(x)$. The multiplicative valuation is $v(x)=\exp(-v_w(x))$, so the exponent is $-(v(x)).\log$. [Value of an unramified character on local ideles](/proof/notes?file=src%2FLib%2FClassField%2FHeckeL%2FHeckeContinuation.lean#l23-charunramifiedatapply_locidele_eq_zpow) · [Lean source · Applying the local formula to the finite part](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean&view=source&end=30#L28)

### L32 heckePolyOp_eq_sum

On a spherical vector $v$, express each basic double-coset operator as a sum over right-coset representatives because right multiplication by the maximal compact subgroup fixes $v$. Group the double cosets by the dimensions of the corresponding residue subspaces $U$. Multiplying by the polynomial coefficients gives weights $c_X(U)$. In the split coordinates at $w$ one may use the transpose of `basicCosetRep`. At the conjugate place the unitary coordinates use inverse transpose, so the $\bar w$ sum uses the corresponding inverse representatives. This gives the two finite sums. [Lean source · Spherical double cosets and inverse representatives at the conjugate place](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean&view=source&end=37#L32)

### L39 HeckeChar.norm_atUnif

Hecke characters take values in the unit circle. The value on the uniformizer idele is therefore also on that circle and has norm $1$. [Lean source · The norm of a unit-circle value](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean&view=source#L39)

### L43 isSphericalWith_trivialHecke

Let $v$ be fixed by the entire finite adelic group. In particular the maximal compact subgroup fixes $v$. Every representative in the spherical expansion sends $v$ to itself. The Hecke polynomial thus acts by $\sum_{U\le k_w^n}c_X(U)$ times $v$. Applying the $q$-binomial identity to the full space gives $T_q(n,X)$. [Lean source · Using the fixed vector and the full-space $q$-binomial identity](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean&view=source&end=45#L41)

### L49 CharUnramifiedAt.det_maxCompactAt_eq_one

When $g$ lies in the local maximal compact subgroup associated to $w$, its determinant idele is represented by a local unit at $w$. The other supported component is determined by the unitary condition at the conjugate place. The base change of $a$ is unramified at $w$ and has value $1$ there on units. Hence $a(\det g)=1$. [Lean source · Expressing the supported determinant using a local unit](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean&view=source&end=51#L49)

## Two Hecke sums on the Weil datum

### L61 sum_heckePolyCoeff_smul_pairWeil

Suppose the datum $f$ is vacuum at $w$ and the base changes of $a,b$ are unramified there. Set $\alpha=a.\mathrm{frobValue}(n,w)$ and $\beta=b.\mathrm{frobValue}(m,w)$. These are unit-circle values times nonzero residue-field factors, so $\alpha,\beta\ne0$. Write $A$ for the residue class of a local integral matrix. [Definition of the uniformizer factors](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FUniformiserScalar.lean#l10-autcharfrobvalue)

In split coordinates the vacuum contributes the indicator of integral matrices. For each basic representative under the Weil action, first test integrality of the transformed matrix. The lattice description of the representative makes this $U\subseteq\ker(A^{\mathsf T})$ on the target side and $U\subseteq\ker A$ for the inverse representatives on the source side. The transpose and conjugate-place coordinates give these two tests. The determinant character contributes $\alpha^{\dim U}$ or $\beta^{\dim U}$ by unramifiedness, including the square-root norm factor for the appropriate rank. Multiplication by $c_X(U)$ therefore gives $c_{\alpha X}(U)$ or $c_{\beta X}(U)$. [Lean source · Calculating the integrality indicator and determinant factor in split coordinates](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean&view=source&end=75#L66)

Sum over the remaining subspaces. The two kernels have dimensions $m-\operatorname{rk}A$ and $n-\operatorname{rk}A$. The $q$-binomial identity gives the following weights on the class $A$

$$
T_q(m-\operatorname{rk}A,\alpha X),\qquad
T_q(n-\operatorname{rk}A,\beta X).
$$

The datum outside the selected places is unchanged. Thus both Hecke sums are local replacement operations `name` weighted by the residue class. [Lean source · Identifying each sum with the $q$-binomial identity on a kernel](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean&view=source&end=77#L58)

### L86 hecke_transfer_of_equivariant

Suppose $\Lambda$ carries the Weil actions on the datum to the two representation actions. The vacuum at $w$ transforms under the maximal compact group by the determinant character, which is $1$ by unramifiedness. Thus $\Lambda(f)$ is spherical on both sides. Apply the spherical expansions to express each Hecke action by the weighted datum just computed, then apply $\Lambda$.

For the same residue class $A$, we have $m-\operatorname{rk}A=h+(n-\operatorname{rk}A)$. Separate the first $h$ factors to get

$$
T_q(m-\operatorname{rk}A,\alpha X)
=T_q(h,\alpha X)\,
T_q\left(n-\operatorname{rk}A,\ \beta\,\frac{q^h\alpha X}{\beta}\right).
$$

The first factor is independent of $A$ and can be taken outside the local replacement `name`. The second is the source Hecke sum at parameter $q^h\alpha X/\beta$. The source uses inverse representatives at the conjugate place, giving transfer between the target at $w$ and the source at $\bar w$. [Lean source · Sphericity, the two Hecke sums, and factorization](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean&view=source&end=96#L81)

## Applying transfer to bilinear lifts

### L101 hecke_transfer_of_pairing

View the bilinear map $B$ as sending the datum to a linear map $W\to Z$. Extend $B$ linearly from its subspace to the entire vector space. Each Weil translate used has a witness in the original subspace, so the extension agrees with the original map there. The source action on $\operatorname{Hom}(W,Z)$ precomposes by $\pi(g)^{-1}$ and the target action postcomposes by $\rho(h)$. The equivariance of $B$ is exactly the preceding equivariance of $\Lambda$ for these actions.

Evaluate the resulting map at the spherical vector $v$. Evaluation preserves target sphericity. The source action precomposes by inverses, so the Hecke adjoint identity turns the source operator at the conjugate place into the Hecke operator at $w$ on the input vector. Thus [Adjoint identity for spherical Hecke operators](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean#l232-heckepolyop_adjoint)

$$
P_w^\rho(X)\,B(f,v)
=T_q(h,\alpha X)\,B\!\left(f,P_w^\pi(q^h\alpha X/\beta)v\right).
$$

[Lean source · Extending to linear maps, evaluating, and using the Hecke adjoint](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean&view=source&end=110#L98)

### L115 isSphericalWith_formLift

The compatible Weil arrow makes `formLift` satisfy the bilinear equivariance in the datum and the source form. Apply it to the spherical eigenvector $y$. If the source polynomial acts on $y$ by a scalar polynomial $p$, bilinearity pulls the scalar out of the lift. The lifted form is spherical with eigenvalue polynomial $T_q(h,\alpha X)\,p(q^h\alpha X/\beta)$. [Lean source · Applying the bilinear transfer to the lift of a form](/?file=src%2FLib%2FWeil%2FUnramified%2FHeckeTransfer.lean&view=source&end=119#L112)
