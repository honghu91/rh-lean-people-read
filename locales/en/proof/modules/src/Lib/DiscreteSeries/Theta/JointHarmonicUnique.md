# Weight comparison for matching parameters and uniqueness of joint harmonics

Put $n=|R|$, $m=|C|$, and $\eta_{r,c}=\sigma\varepsilon_r\varepsilon'_c$. The centered row and column parameters are $\xi_r,\xi'_c$. The relative row weight is $a_r=\Lambda_r-v_r$ and the relative column weight is $a'_c=\Lambda'_c-v'_c$. The proportionality factor will be determined by evaluating at the point with value $1$ at matched positions and $0$ elsewhere. [Proof · Definition of matching parameters](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean#l124-ismatch)

### L14 int_unit_val_eq_one_or_neg_one

For an invertible integer $x$, some integer $y$ has $xy=1$. Hence $|x||y|=1$, giving $x=1$ or $x=-1$. [Lean source · The two integer units](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean&view=source&end=15#L14)

### L24 polarisation_eq_of_isCompactPrimitive

Suppose the compact row raising operators and the column Laplacians of the swapped model annihilate $P$. Write $D_{ab}^s P=\sum_{\eta_{b,c}=s}X_{a,c}\partial_{b,c}P$ for the signed polarization. Fix same-sign rows $a,b$ and set $U_{a;c,d}=-\partial_{a,c}\partial_{a,d}P$ for a positive-negative column pair $(c,d)$. The Fischer adjoint moves the two multiplication operators across the pairing as derivatives, giving

$$
\langle D_{ba}^{-s}P,D_{ab}^sP\rangle_F
=N_{ab}:=\sum_{\eta_{a,c}=1,\ \eta_{a,d}=-1}
\langle U_{a;c,d},U_{b;c,d}\rangle_F .
$$

The column indices have opposite signs and are therefore distinct, so moving the derivatives introduces no diagonal term. This holds for both $s=\pm1$. [Proof · Multiplication and differentiation are Fischer adjoints](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FFischerDecomposition.lean#l51-fischerinner_x_mul) · [Lean source · The two polarizations paired as second derivatives](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean&view=source&end=35#L24)

For $a\ne b$, injectivity of $l$ gives $l_b<l_a$ or $l_a<l_b$. One compact raising operator annihilates $P$, equating a positive polarization with the negative polarization in the reverse direction. Choose the corresponding $s$. The left side of the displayed identity is a squared norm, so $N_{ab}\ge0$. The term $N_{aa}$ is itself a sum of squared norms of second derivatives, hence nonnegative. For each $(c,d)$ the column Laplace equation gives $\sum_{\varepsilon_b=\varepsilon_a}U_{b;c,d}=0$, since the swapped model selects those rows. Consequently $\sum_{\varepsilon_b=\varepsilon_a} N_{ab}=0$, and nonnegativity gives each $N_{ab}=0$. When $s l_b<s l_a$, the same identity gives $\|D_{ab}^sP\|_F^2=0$, so the polarization annihilates $P$. [Lean source · The column Laplacian makes the sum of nonnegative pairings vanish](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean&view=source&end=43#L36)

Suppose also $E_{aa}P=\Lambda_a P$ and $k=s a_a\ge0$. The diagonal action formula gives $D_{aa}^sP=D_{aa}^{-s}P+kP$. Substitute into $N_{aa}=0$ to obtain

$$
0=\|D_{aa}^{-s}P\|_F^2+
k\sum_{\eta_{a,d}=-s}\|\partial_{a,d}P\|_F^2.
$$

Thus $D_{aa}^{-s}P=0$ and $D_{aa}^sP=kP$. The pairing $\langle D_{aa}^{-s}P,P\rangle_F$ equals the sum of squared derivative norms in that equation. Hence even for $k=0$ all the opposite-sign derivatives vanish. [Lean source · Diagonal weight and vanishing in the opposite-sign variables](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean&view=source&end=48#L44)

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean&view=source&end=48#L24)

### L51 FockDualPair.IsJointHighest.isPreJointHarmonic

A joint highest vector is nonzero. Its row weight is already that of the specified lowest compact type, and the column highest-weight condition gives the compact raising equations. Every mixed derivative for an opposite-sign pair is zero, so their sums, the two Laplacians, are zero. These are the preliminary joint harmonic conditions. [Lean source · Termwise harmonicity implies the Laplace equations](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean&view=source&end=52#L50)

### L55 HCParam.HasGap.two_mul_lowestKType_sub_vacuumWeight

The lowest $K$-type is $\lambda+\rho-2\rho_c$, where $l=2\lambda$ and $\rho_c$ uses only same-sign roots. The parity condition in the gap hypothesis makes division by two exact in the weight definition. Thus

$$
2\Lambda_r=l_r+\sum_j\varepsilon_r\varepsilon_j\operatorname{sgn}(l_j-l_r).
$$

On the other hand, $v_r=\gamma-\#\{c:\eta_{r,c}=-1\}$, or $2v_r=2\gamma-m+\sum_c\eta_{r,c}$. Subtract and use $\xi_r=l_r-2\gamma+m$ to get

$$
2a_r=\xi_r+\sum_j\varepsilon_r\varepsilon_j\operatorname{sgn}(l_j-l_r)-\sum_c\eta_{r,c}.
$$

[Lemma · Twice the lowest compact weight](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean#l123-two_mul_lowestktype) · [Lean source · Counting negative variables and subtracting the vacuum weight](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean&view=source&end=60#L54)

### L64 IsMatch.hasLargeGap

There are $|\iota|=nm$ variables. If $A\le nm$, then expanding the cube gives $500n^3+A\le500(n+m)^3$. Matching gives the gap on the right, hence also the smaller threshold $500n^3+A$. [Lean source · Lowering the gap to the row-group threshold](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean&view=source&end=65#L64)

### L71 IsMatch.sum_cols_le_sum_rows

By injectivity of the parameters on both sides, matching gives a partial bijection. Suppose $G(c)\le F(r)$ on each matched pair, $F(r)\ge0$ on unmatched rows, and $G(c)\le0$ on unmatched columns. Compare the matched terms pairwise and add the unmatched terms on their respective sides to obtain $\sum_c G(c)\le\sum_r F(r)$. [Lean source · Comparing the matched and unmatched summands](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean&view=source&end=76#L71)

### L80 IsMatch.lowestKType_sub_vacuumWeight_eq_neg

Fix a match $(r,c)$ and write $\tau=\eta_{r,c}$. Then $\xi'_c=-\xi_r$ and $\tau\xi_r>|n-m|$. For row $j$ and column $d$ write

$$
A_j=\varepsilon_r\varepsilon_j\operatorname{sgn}(l_j-l_r),\qquad
B_d=\varepsilon'_c\varepsilon'_d\operatorname{sgn}(l'_d-l'_c).
$$

Apply L55 and the same formula after exchanging the sides to get

$$
2(a_r+a'_c)=\sum_j(A_j+\eta_{j,c})+\sum_d(B_d-\eta_{r,d}).
$$

For another match $(j,d)$, put $h=\operatorname{sgn}(\xi_j-\xi_r)$, $p=\varepsilon_r\varepsilon_j$, and $q=\varepsilon'_c\varepsilon'_d$. Opposite centered parameters give terms $p(h+\tau)$ and $-q(h+\tau)$. They cancel if $p=q$. If $p\ne q$, the matching sign of $(j,d)$ is $-\tau$. Its centered value lies in the interval on the opposite side from $\xi_r$, so $h=-\tau$ and the terms again cancel.

An unmatched row has centered parameter with absolute value less than $n-m$, so $h=-\tau$ and its row term vanishes. The analogous column condition makes each unmatched column term vanish. The full sum is zero, giving $a_r=-a'_c$. [Lean source · Comparing the two weight sums by matching](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean&view=source&end=86#L78)

### L88 IsMatch.sign_mul_lowestKType_sub_nonneg

Fix a row $r$ and sign $s$ with $s\xi_r>m-n$. Set $\Delta=n-m$, $t_j=s\xi_j$, and $v_j=\lfloor(t_j+\Delta)/2\rfloor$. The integers $t_j+\Delta$ are odd and distinct by injectivity. Thus the $v_j$ are distinct and $v_r\ge0$. Consequently $S=\{j:0\le v_j\le v_r\}$ satisfies $|S|\le v_r+1$.

Use L71 with the row and column functions respectively given by

$$
F(j)=\varepsilon_r\varepsilon_j\operatorname{sgn}(t_j-t_r)
+2\mathbf1_{j\in S}-1,\qquad G(d)=s\eta_{r,d}-1.
$$

The value $G(d)$ is either $0,-2$. If $F(j)<0$ in a match $(j,d)$, then $F(j)=-2$ and $j\notin S$. First, if $t_j<t_r$ and the row signs agree, then $v_j<0$. The matching threshold $|t_j|>|\Delta|$ gives $t_j<0$, hence $s\eta_{r,d}=-1$. Second, if $t_j>t_r$ and the row signs are opposite, then $t_j>-\Delta$. The matching threshold gives $t_j>0$, and the opposite row signs again give $s\eta_{r,d}=-1$. Therefore $G(d)\le F(j)$ in every case.

If row $j$ is unmatched, then $|t_j|<\Delta$, so $v_j\ge0$. If $t_j\le t_r$, this puts $j\in S$. If $t_j>t_r$, the difference satisfies $t_j-t_r<2\Delta\le2n$. The gap between opposite-sign parameters is at least $2n$, so these row signs agree. Both cases give $F(j)\ge0$. An unmatched column automatically has $G(d)\le0$. By L71 this gives

$$
\sum_d s\eta_{r,d}
-\sum_j\varepsilon_r\varepsilon_j\operatorname{sgn}(t_j-t_r)
\le -\Delta+2|S|.
$$

Substitute into L55 to obtain $2s a_r\ge t_r+\Delta-2|S|\ge -1$, using $t_r+\Delta=2v_r+1$. The left side is even, so it is nonnegative. [Lean source · Counting the centered parameters and comparing the matched weights](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean&view=source&end=97#L88)

### L107 IsMatch.unique

Let $x$ be the point with value $1$ at the matched positions and $0$ elsewhere. We first show that every nonzero preliminary joint harmonic polynomial $F$ satisfies $F(x)\ne0$. If $F(x)=0$, the translate $F_x(X)=F(X+x)$ is still nonzero and has no constant term. Choose a nonzero monomial coefficient at the smallest degree $d>0$ and pick a variable $(r,c)$ occurring in it. Decrease that variable's exponent by one to obtain index $\mu$. Then $(\partial_{r,c}F_x)_\mu$ is the chosen coefficient times a positive integer, so is nonzero. [Lean source · Translation to the matched point and a minimal-degree monomial](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean&view=source&end=117#L107)

Differentiation commutes with translation. Consider a polarization identity $\sum_i X_{b(i)}\partial_{a(i)}F=G$ with $G=0$ or $G$ a scalar multiple of $F$. After translation, the coefficient at $\mu$ of degree $d-1$ on the right is zero. All left-side terms still containing $X_{b(i)}$ give zero there, since they require coefficients of $F_x$ of lower degree. If exactly one multiplication variable is at a matched position, the only remaining term is the $\mu$ coefficient of the corresponding $\partial_{a(i)}F_x$. This rules out $a(i)=(r,c)$. [Lean source · Isolating a single derivative in the translated equation](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean&view=source&end=122#L118)

Write $s=\eta_{r,c}$. If $s\xi_r<n-m$, L88 and the diagonal conclusion of L24 for sign $-s$ give $\partial_{r,c}F=0$. Hence consider $s\xi_r\ge n-m$. The row $r$ must match a column $c_0$, since the bound for an unmatched row is $|\xi_r|<n-m$. The matching threshold gives $s\xi_r>|n-m|$ and makes the matching sign $s$. Thus $c$ and $c_0$ have the same sign.

If $c=c_0$, use the diagonal polarization $D_{rr}^sF=(s a_r)F$ from L24. Its unique matched multiplication variable is $(r,c)$, ruled out by the coefficient argument. If $c\ne c_0$ and $s l'_{c_0}<s l'_c$, the vanishing polarization of sign $-s$ on the swapped side links derivatives in column $c$ to multiplication variables in column $c_0$. The unique matched multiplication variable is $(r,c_0)$, so the same argument applies.

The remaining order is $s l'_c<s l'_{c_0}$. From $\xi'_{c_0}=-\xi_r$ infer $s\xi'_c<-s\xi_r<-|n-m|$. Thus column $c$ matches a row $r_0$ with $s\xi_{r_0}>s\xi_r$. Its matching sign is $s$, so $r_0$ and $r$ have the same sign and $s l_r<s l_{r_0}$. In the vanishing row polarization of sign $s$, $D_{r_0 r}^sF$, the unique matched multiplication variable is $(r_0,c)$ and the corresponding derivative is at $(r,c)$. This is also excluded. The contradiction to the selected nonzero derivative coefficient proves $F(x)\ne0$. [Lean source · Excluding every variable using matching and the polarization equations](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean&view=source&end=130#L123)

Let $P,Q$ satisfy the preliminary joint harmonic conditions. The preceding result makes the quotient $b=P(x)/Q(x)$ well defined. The polynomial $P-bQ$ satisfies the same linear differential and weight equations and vanishes at $x$. If it were nonzero, the preceding result would give a nonzero value at $x$. Thus $P=bQ$. [Lean source · Proportionality from evaluation at the matched point](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean&view=source&end=132#L131)

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean&view=source&end=132#L107)
