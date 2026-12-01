# Holomorphic weight minors, circle means, and uniqueness

Let $J=\operatorname{diag}(\varepsilon)$, let $o$ assign distinct indices with the positive coordinates first, and let $u_{\tau,i}$ be the integer weights at each place. Write $m_w(x)$ for the product of principal minors of weight $w$, and $m_u^{\rm hol}(h)$ for the holomorphic weight-minor function. The latter is the product over archimedean places of the ratios $m_{u+c\,1_+}(h_\tau)/m_{c\,1_+}(h_\tau)$, where $c_\tau=2\sum_i|u_{\tau,i}|$. [Definition of holomorphic weight minors](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean#l178-holminors "Starts at the first subsection for these definitions or lemmas")

The circle-mean argument first constructs a factorization into integral matrix functions near the identity, then extends the identity along analytic curves in the unitary group. [Circle mean on the full group from a local integral factorization](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean#l167-isholofweightcircle_mean_weightminors)

### L16 holMinors_ite_sign

Suppose $w$ is constant with values $a,b$ on the positive and negative coordinates respectively, with $a\le b$. Write $D_+(g)$ for the positive principal minor. If both signs occur, the shift $c=2\sum_i|w_i|$ gives $a+c\ge b$. The numerator weight $w+c\,1_+$ has baseline value $b$ on all coordinates, with an extra $a+c-b$ on the positive coordinates. Its product of minors is therefore $(\det g)^b D_+(g)^{a+c-b}$. The denominator is $D_+(g)^c$. The unitary block identity $g_{++}^*g_{++}=I+g_{-+}^*g_{-+}$ gives $D_+(g)\ne0$, so

$$
m_w^{\rm hol}(g)=\frac{(\det g)^b}{D_+(g)^{b-a}}.
$$

If only one sign occurs, the weight is constant. The formula follows using either the empty principal minor $1$ or the full minor $D_+(g)=\det g$. [Formula for adding weight on a set of coordinates](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FExpSurjective.lean#l55-weightminors_add_ite) · [Lean source · Expanding the shifted quotient and canceling the common factor](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicMinor.lean&view=source&end=20#L16)

### L22 holMinorsPi_one

Every principal minor and the determinant of the identity matrix is $1$. At each place both the numerator and denominator are $1$. Their product gives $m_u^{\rm hol}(1)=1$. [Lean source · Evaluating the holomorphic minors at the identity](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicMinor.lean&view=source&end=22#L22)

### L27 IsPosFirstOrder.isKDominant_shift

Suppose $u$ is nonincreasing in the order $o$ within each sign. Consider $u+c\,1_+$ and $c\,1_+$. The shift is the same on coordinates of equal sign, preserving their order. For coordinates of opposite signs the positive one comes first, and $c=2\sum_i|u_i|\ge |u_i|+|u_j|$, so the positive coordinate $u_i+c$ is at least the negative coordinate $u_j$. The same comparison holds for $c\,1_+$. Both new weights are dominant among all the coordinates. [Lean source · Using the positive-sign shift to obtain full dominance](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicMinor.lean&view=source&end=29#L26)

### L34 isHolOfWeight_holMinorsPi

By L27 the numerator and denominator weights are dominant for all coordinates, so their weight-minor functions have analytic extensions. For a unitary element $h$ and an invertible upper triangular matrix $b$, the extension at $hb$ is its value at $h$ times the associated diagonal character. At $h$ the denominator is a nonnegative integer power of the positive principal minor, so it is nonzero. At $hb$ it is multiplied by a nonzero diagonal character and remains nonzero. Take the quotient of the two analytic extensions at these points. The ratio of their diagonal characters has weight $u$, giving the required holomorphic transformation law. [Holomorphy of weight minors with a dominant weight](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean#l86-isholofweight_weightminors) · [Lean source · Quotient of the extensions at the two shifted weights](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicMinor.lean&view=source&end=38#L31)

### L46 IsHolOfWeight.circle_mean_holMinorsPi

Let $F$ be holomorphic of weight $u$. Put $d(s)=\operatorname{diag}(s^{o_i})$ and $\chi_u(s)=\prod_{\tau,i}s^{o_i u_{\tau,i}}$. Write $H(h)=\prod_\tau m_{c_\tau1_+}(h_\tau)$ for the nonzero denominator. Multiplication by $H$ makes the weight of $FH$ equal to the fully dominant weight $u+c\,1_+$, so we can apply the ordinary weight-minor circle mean to $FH$.

Left multiplication by $d(s)$ scales each selected row of a principal minor by its diagonal entry. Thus $H(d(s)h)=\chi_{c1_+}(s)H(h)$ and this phase cancels the extra factor in the shifted weight. Also $H(1)=1$, so the right-hand side of the ordinary mean formula is $F(1)\prod_\tau m_{u_\tau+c_\tau1_+}(h_\tau)$. Divide both sides by $H(h)$ to obtain

$$
\int_{|s|=1} F(d(s)h)\chi_u(s)^{-1}\,ds=m_u^{\rm hol}(h)F(1)
$$

Here $ds$ is Haar probability measure on the circle. [Circle mean for a fully dominant weight](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean#l167-isholofweightcircle_mean_weightminors) · [Lean source · Averaging at the shifted weight and dividing by the nonzero denominator](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicMinor.lean&view=source&end=51#L42)

### L58 IsHolOfWeight.integral_mul_conj_holMinorsPi

Write $m=m_u^{\rm hol}$ and assume $F\bar m$ is integrable for the group measure in the theorem. Left multiplication by the diagonal torus $d(s)$ preserves this measure, so the group integral can be evaluated by first averaging over the circle action. Row scaling gives $m(d(s)h)=\chi_u(s)m(h)$. Since $\chi_u(s)$ has modulus one, $\overline{m(d(s)h)}=\chi_u(s)^{-1}\overline{m(h)}$. By L46,

$$
\int_{|s|=1}F(d(s)h)\overline{m(d(s)h)}\,ds
=F(1)|m(h)|^2.
$$

Now integrate over $h$. If $F(1)\ne0$, the circle average is integrable, so division by this nonzero constant shows that the square integral is finite. If $F(1)=0$, the circle average is identically zero. The full group integral on the left is zero, and the right-hand side is zero under Lean's total Bochner integral convention. Both cases give $\int F\bar m=(\int |m|^2)F(1)$. [Averaging a measure-preserving circle action first](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean#l153-integral_eq_of_circle_mean) · [Lean source · Integrating the circle mean over the group](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicMinor.lean&view=source&end=63#L53)

### L67 IsHolOfWeight.eq_holMinorsPi_mul

Assume also that $F(h^{-1})=\overline{F(h)}$. The upper triangular transformation law for the holomorphic weight gives $F(hd(s))=\chi_u(s)F(h)$ for right multiplication by the torus. Invert the point under left multiplication and then take the conjugate to obtain

$$
F(d(s)h)=\overline{F(h^{-1}d(s)^{-1})}
=\chi_u(s)F(h).
$$

The integrand on the left in L46 is therefore constant with value $F(h)$, and the right-hand side is $m_u^{\rm hol}(h)F(1)$. Thus the value at the identity and the holomorphic weight minors determine $F$ uniquely. [Right torus transformation for a holomorphic weight](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean#l80-isholofweightapply_mul_diagtorus) · [Lean source · Converting right weight to left weight by inversion and conjugation](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicMinor.lean&view=source&end=70#L65)
