# Shell summation and frequency decay at a complex place

Write $n=\varrho+1$, $k=|\kappa|$, $V_a=\operatorname{vol}U(a)$, and $\Theta=\operatorname{bandConst}$. At the complex place $\operatorname{md}(z)=|z|^2$ and the Plancherel constant is $\pi^2$.

### L18 IsCutBessel

Combine the conditions on the full Bessel function $F_0$ and its cutoff $F$ with the numerical hypotheses for the complex place. The former comprise the support, squared integrals, and cutoff error. The latter give the relations and lower bounds for $\rho,b,s$. [Conditions for a Bessel cutoff pair](/proof/notes?file=src%2FNew%2FFilling%2FBesselSystem.lean#l85-iscutpair) · [Numerical hypotheses at the complex place](/proof/notes?file=src%2FNew%2FRealPlace%2FComplexGauge.lean#l18-realplacesizes) · [Lean source · Combining the two sets of hypotheses](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=18#L16)

### L26 IsCutBessel.formConst

Let $\lambda$ be the ratio of the full complex-place level measure to the original Haar measure, and let $I$ be the coordinate index set of the Bessel function. Normalize the local form by the factor $(V_k/V_r)/(\lambda|I|)^2$. [Lean source · Normalization constant for the pairing form](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=26#L24)

### L28 IsCutBessel.isCut_complexLevel

The Bessel transformation law of the cut function $F$ matches $g_0=1$ at the complex place. If $F(x)\ne0$, the cutoff-pair condition bounds its Bessel size by $b^{6n+2}=\rho$. There is then a $u\in\mathcal U$ for which $ux$ has operator norm at most $\rho$, placing $ux$ inside the complex-place box. [A norm-bounded representative from the Bessel size](/proof/notes?file=src%2FNew%2FRealPlace%2FFrameNorm.lean#l38-exists_norm_le_of_besselsize_le) · [Lean source · Choosing a representative in the box from the Bessel size](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=30#L28)

### L32 IsCutBessel.volumeExponent_eq

The orthonormal part at the complex place has $k-1$ coordinates, and the number of extra hyperbolic pairs is $m=0$. Thus the volume exponent is $(k-1)-(3n+1)=s$, using $k=s+3n+2$. [Lean source · Substituting the number of complex-place coordinates](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=33#L32)

### L38 IsCutBessel.exists_gauge_isHead

Write $P_l=\prod_{a<l}p_a$ and $Q_l=\prod_{a<l}q_a$. Start at scale $\rho$ and successively take the maximum of the current $L$ and $|P_l|^{-1},|Q_l|^{-1}$ for $1\le l\le j$. In the final scale the inverses of all partial products in both sequences belong to $B_1$, and the inverse of the empty product belongs to $B_1$ as well. Both sequences of units therefore satisfy the head condition of length $j$. [Lean source · Increasing the scale to accommodate the two heads](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=48#L38)

If all $|P_l|,|Q_l|\le R$ with $R\ge\rho$, then each reciprocal $z$ incorporated into the maximum satisfies $z\ge R^{-1}$. Write $\ell_K(z)=z^K\min(1,z)^6$. Then

$$
\max(L,z)^K\le L^K R^{K+6}\ell_K(z).
$$

For $z\le1$, the left side is $L^K$ and $R^{K+6}z^{K+6}\ge1$. For $z\ge1$, the right side bounds both $L^K$ and $z^K$. Start with $\rho^K\le R^{K+6}$ and multiply by the factors from both sequences, $2j$ in total. This gives $L^K\le R^{(K+6)(2j+1)}h_K(p)h_K(q)$, where $h_K$ multiplies the damped weights of the successive partial products. [Definition of the head weight](/proof/notes?file=src%2FNew%2FFilling%2FEichlerFlag.lean#l72-headweight) · [Lean source · Bounding each maximum and inducting over the product](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=48#L41)

### L56 IsCutBessel.formConst_mul_lintegral_le

Assume $j\le\varrho$, $I$ is nonempty, and $p,q$ satisfy the head condition for scale $L\ge\rho$. Let $W$ be a Bessel function at the same frequency, zero away from the near points at level $j$, with quotient squared norm $\|W\|_2^2\le\epsilon^2|I|$ for $\epsilon\ge0$. Take $t\ge1$ and let $f\ge0$ be bounded by the majorant of the pairing form. Write $\mathcal D_j$ for the product of self-norm terms at this scale. If $t>1$, assume in addition $f^2\le (\pi^k\rho^{24k}/t^s)^2\mathcal D_j$. Put [Definition of the product of self-norm terms](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l80-gaugeselfnormproduct)

$$
T_i=tL^{11ni},\qquad
X_i=\{x:\max_{a,b}|(x-I)_{ab}|\le T_{i+1}^{99n}\}.
$$

The sets are increasing and exhaust the group. The first shell is $X_0$, followed by $X_i\setminus X_{i-1}$. At shell $i$, use the position scale $T_{i+1}^{99n}$ to apply the position integral bound. [Position integral bound](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l326-gaugelintegral_positions_le) · [Lean source · Exhausting the group by increasing position sets](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=77#L52)

On shell $i\ge1$, suppose the self-pairing kernel is nonzero and both Weyl translates satisfy the near conditions. If every set of possible values at a level $a\ge j$ has volume greater than $\pi/T_i^2$, each contains a point outside the open disk of radius $T_i^{-1}$. Choose such a $c_a$, which is nonzero and satisfies $|c_a^{-1}|\le T_i$. The cutoff condition also puts the two base points into the original box. Their matrix difference thus has size $2$ in the scale $T_i$. Since $L^{10n}\le T_i$, the bound on the matrix difference from the sets of values gives size $99n$ for $x-I$ in this scale. This would give $x\in X_{i-1}$, a contradiction. Hence at least one subsequent level has value set of volume at most $\pi/T_i^2$. Use this in the square bound for the majorant. When $\pi/T_i^2\ge1$, that bound only needs the ordinary level mass condition. [Bounding matrix differences from the possible level values](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l215-gaugehasmatsize_sub_one_of_floorvalues) · [Square bound for the pairing majorant](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l368-gaugeformmajorant_sq_le) · [Lean source · A small value-set volume on the outer shells](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=101#L87)

On shell zero, use the assumed square bound when $t>1$ and the ordinary level mass when $t=1$. The quadric fiber bound at size $7$ gives $\Lambda_0^{1287n}$ for $\Lambda_0=\rho^2$. A complex disk of size $11$ has volume at most $\Lambda_0^{12}$, and there are $k-1$ orthonormal coordinates. Thus the mass bound at level $j$ can be $V=\rho^{2574n+24(k-1)}$. In the square estimate on the outer shells take $\sigma=\pi/T_i^2$. Since $s\le k$, we have $\sigma^{s/2}V\le\pi^k\rho^{24k+9999n}/T_i^s$. The zero shell satisfies the same bound. Thus on each shell [Fiber bound for the quadric](/proof/notes?file=src%2FNew%2FRealPlace%2FFlatCharts.lean#l135-gaugehasfibrebound_floorquadric) · [Obtaining the floor mass from the fiber bound](/proof/notes?file=src%2FNew%2FRealPlace%2FWeightPlancherel.lean#l49-gaugefloormassle_one)

$$
f^2\le e_i^2\mathcal D_j,\qquad
e_i=\frac{\pi^k\rho^{24k+9999n}}{T_i^s}.
$$

For the two pairing norms, use Cauchy–Schwarz on the inner products and compare the resulting integrals with the Haar quotient measure. The bounds $\|F\|_2^2\le|I|$ and $\|W\|_2^2\le\epsilon^2|I|$ show that the square root of their product is at most $\epsilon(\lambda|I|)^2$. This cancels the denominator of the form constant. [Haar quotient measure at the complex place](/proof/notes?file=src%2FNew%2FRealPlace%2FComplexGauge.lean#l50-realplacesizeshaarratio_spec) · [Lean source · Pairing norms and the square bounds on each shell](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=92#L83)

Apply the position integral bound to each shell. Since $\Lambda'=T_{i+1}^{198n}$, the position factor is $T_{i+1}^{E}$ with $E=9{,}900{,}000n^3$. Combining it with the denominator of $e_i$ gives

$$
\frac{T_{i+1}^{E}}{T_i^s}=t^{E-s}L^{11nE}\bigl(L^{-11n(s-E)}\bigr)^i.
$$

Since $s>10^9n^3$, the ratio $L^{-11n(s-E)}$ is at most $1/2$, so the geometric sum is at most $2$. The level modulus factors are all one. The Plancherel factors multiplied by $\pi^kV_k/V_r$ give $\pi^{2(k-1)\varrho+k}V_k/V_r\le\Theta$. Using $2\le L$ and $\rho\le L$, the remaining powers are bounded by $L^{11nE+3\cdot10^6n^3+9999n+3}\le L^{10^9n^4}$, with $\rho^{24k}$ retained. Thus $\kappa_j\int f\,d\mathbb M$ multiplied by the form constant is at most $\Theta L^{10^9n^4}\rho^{24k}t^{E-s}\epsilon$. [The band-limit constant](/proof/notes?file=src%2FNew%2FFilling%2FBesselSystem.lean#l24-shapebandconst) · [Lean source · Bounding the sum over shells by a geometric series](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=82#L74)

[Lean source](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=101#L56)

### L106 IsCutBessel.lintegral_formMajorant_ne_top

Choose a finite scale at which $p,q$ both satisfy the head condition. Set $W=F$, $f=\mathcal I_j^+$, and $t=\epsilon=1$. The cut function satisfies the required squared-integral and near-point conditions. The resulting upper bound is finite. The form constant and head density are both positive and finite, so $\int\mathcal I_j^+\,d\mathbb M$ is finite. [Lean source · Taking $t=\epsilon=1$ and dividing by positive factors](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=110#L103)

### L115 IsCutBessel.norm_floorForm_le

Let $y$ be a nonzero complex number and let $|\omega|\le1$ pointwise. Assume that for every gauge for which $p$ meets the head condition and at every position $x$, the quantity $f=\mathcal F_j(x;\omega)$ satisfies $f^2\le(\pi/|y|)^{2(k-1)}\mathcal D_j(x)$. Compare the absolute values of the two families of partial products with $R=\rho^{9n}$. If a partial product of $p$ or $q$ exceeds $R$, a nonzero self-pairing kernel and the two Weyl near conditions cannot hold together. Those conditions give box representatives, and the leading minor bound would give size $9n$ for these products at the scale $\rho$. Thus the square estimate for the majorant allows $\sigma=0$. Since $s>0$, the majorant vanishes, so $f=0$ and the claimed bound holds. [Bounding the initial products using minors](/proof/notes?file=src%2FNew%2FRealPlace%2FSize.lean#l150-sizeminors_mem_ofsize) · [Lean source · The form vanishes when a partial product is too large](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=131#L112)

Otherwise choose the head scale $L$ using $K=n^6$, and take $t=\max(1,\rho^{24}|y|)$. If $t>1$, use $k-1\ge s$ and $|y|>\rho^{-24}$ to get

$$
(\pi/|y|)^{k-1}\le (\pi\rho^{24})^k/t^s .
$$

Apply the shell estimate with $W=F$ and $\epsilon=1$. Set $m=k-n^7$. The numerical hypotheses give $10^9n^4\le n^6$ and $E-s\le-(m+6)$, the latter equivalent to $E+3n+8\le n^7$. Since $t\ge1$, $\rho^{24}/t\le|y|^{-1}$, and $t^{-1}\le\min(1,|y|^{-1})$, we obtain

$$
\rho^{24k}t^{E-s}\le
\rho^{24n^7}(\rho^{24}/t)^m t^{-6}
\le \rho^{24n^7}\ell_m(|y|^{-1}).
$$

The head scale bound replaces $L^{n^6}$ by $\rho^{9n(n^6+6)(2j+1)}h_{n^6}(p)h_{n^6}(q)$. Substitute $\rho=b^{6n+2}$ in the two powers of $\rho$ and use $j\le n-1$. The total exponent of $b$ is $(6n+2)[24n^7+9n(n^6+6)(2j+1)]$, at most $2000n^9$. Finally bound the absolute value of the form by $\kappa_j\int f\,d\mathbb M$ to obtain the band-limit estimate. [Comparison of the form with the integral of its modulus](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l178-levelenorm_floorform_le) · [Lean source · Passing to the damped frequency and the head weights](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=144#L132)

[Lean source](/?file=src%2FNew%2FRealPlace%2FComplexShells.lean&view=source&end=144#L115)
