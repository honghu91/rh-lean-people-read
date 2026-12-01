# Joint harmonic polynomials from layered minors

Write the polynomial variables for the row and column dual pair as $X_{r,c}$, with signs $\eta_{r,c}=\sigma\varepsilon_r\varepsilon'_c$. Each layer supplies row and column lists $\rho_t$ and $\kappa_t$ of the same length, defining a minor. The product satisfies the highest-weight conditions by the layer identities below, and matching parameters supply the layers. [Definitions of the row and column oscillator operators and matching parameters](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean)

The signs and order of the matching parameters determine the relative weights used for the layers. [Relative weights on the two sides of a match are opposite](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean#l80-ismatchlowestktype_sub_vacuumweight_eq_neg) · [Evaluation at the matching point fixes the scalar after construction](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean#l107-ismatchunique)

### L18 derivation_prod_det

Suppose a derivation $D$ applied to column $i$ of a matrix $M_t$ gives a combination of its columns with coefficients $N_{t,ij}$. The product formula for the determinant and the Leibniz rule give $D(\det M_t)$ as the sum of determinants with one column differentiated at a time. Expand the combined column. Terms involving a different column have a repeated column and vanish. Only $N_{t,ii}\det M_t$ remains. Summing over $i$ gives $\operatorname{tr}N_t\,\det M_t$. Now apply the Leibniz rule to the product of the layer determinants.

$$
D\!\left(\prod_t\det M_t\right)
=\left(\sum_t\operatorname{tr}N_t\right)\prod_t\det M_t.
$$

[Lean source · Differentiating one column at a time and applying the finite product rule](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicExists.lean&view=source&end=26#L17)

### L30 IsLayering

Each layer has distinct rows. If two layers share a row, all the columns in those layers have the same column sign. Suppose a layer contains row $r$, with variable sign $\eta$. If a row $a$ has the same sign as $r$ and $\eta(l_a-l_r)>0$, then $a$ must also occur in that layer. Finally the prescribed weight $\nu_r$ is the row vacuum weight plus the sum of the variable signs over the layers containing that row. [Lean source · Distinct rows, consistent signs, closure, and weight count](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicExists.lean&view=source&end=34#L28)

### L42 IsLayering.isKHighest_and_isHarmonic

Take $P=\prod_t\det(X_{\rho_t(i),\kappa_t(j)})$. For rows $a,b$ of the same sign, the polynomial part of the compact row operator $E_{ab}$ is $X_{a,c}\partial_{b,c}$ on positive variables and $-X_{b,c}\partial_{a,c}$ on negative ones, summed over the columns. There is also a vacuum term for $a=b$. When $l_b<l_a$, a positive term replaces row $b$ by $a$ in a layer, and a negative term replaces row $a$ by $b$. Whenever the replaced row occurs in the layer, closure guarantees the other row is already there. Replacement then gives a repeated row and hence zero determinant. The determinant derivation formula shows that the whole product is killed by these compact raising operators. [The two signed polarizations of the compact row operators](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FFischerDecomposition.lean#l39-fischeroscrows_e_eq_polarisation_sub) · [Lean source · Layer closure makes each replaced-row determinant vanish](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicExists.lean&view=source&end=50#L42)

When $a=b$, the derivation on each minor containing this row counts the variable sign once, because the minor is homogeneous of degree one in its variables from that row. Adding the vacuum weight gives $\nu_a$, so $P$ is a row highest vector of the prescribed weight. For column harmonicity, fix a row. All layers using that row have the same column sign. Thus every opposite-sign variable pair in a row of $P$ has an absent variable, and the corresponding second derivative vanishes. [Lean source · Diagonal weights and harmonicity after swapping](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicExists.lean&view=source&end=54#L44)

[Lean source](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicExists.lean&view=source&end=54#L42)

### L60 IsLayering.joint_highest_prod_det

Assume the layering conditions also hold after interchanging the row and column lists. Each minor then has distinct selected rows and columns, so its variables are distinct. The generic determinant contains the diagonal monomial with coefficient $1$ and remains nonzero after injective renaming of the variables. The complex polynomial ring is a domain, so the product of the nonzero minors is nonzero. Apply L42 in the original and swapped layerings to obtain each highest-weight condition and the harmonicity on the opposite side. Combined with nonvanishing, these four conditions give the joint highest-weight assertion. [Lean source · Nonvanishing of each minor and layering in both orders](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicExists.lean&view=source&end=64#L56)

### L72 IsMatch.isLayering

Assume the parameters match. Write $a_r=\Lambda_r-v_r$ for the relative weight of row $r$ and $\xi_r$ for its centre parameter. Each list of centre parameters is injective, so every row and column has at most one match. For an unmatched row $r$, matching gives $|\xi_r|<|R|-|C|$. For both signs $s=1,-1$ we have $|C|-|R|<s\xi_r$. The sign lemma applies in both directions and gives $a_r=0$. When a match exists, its variable sign $\eta$ satisfies $\eta\xi_r>\big||R|-|C|\big|$, and the same lemma gives $\eta a_r\ge0$. Thus if $a_r\ne0$, the matching sign equals $\operatorname{sgn}(a_r)$. [Direction of the centre parameter controls the relative-weight sign](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean#l88-ismatchsign_mul_lowestktype_sub_nonneg) · [Lean source · Locating each nonzero relative weight and its sign](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicExists.lean&view=source&end=79#L69)

For each layer index $0\le k<\max_r|a_r|$ and each pair of row and column signs, take the matched positions in that sign pair with $k<|a_r|$. Relabel the sign pairs by the given permutation. Uniqueness of the matches ensures distinct rows in a layer and the same column sign whenever a row recurs across layers.

Suppose a layer contains row $r$ and a row $r'$ of the same sign satisfies $\eta(l_{r'}-l_r)>0$. Dominance of the lowest compact-type weight on rows of this sign gives $\eta(a_{r'}-a_r)\ge0$, since the two vacuum weights agree. Hence $\eta a_{r'}\ge|a_r|>k$. It follows that $r'$ has a match with the same variable sign $\eta$ and occurs in the same layer and sign pair. Finally row $r$ occurs exactly $|a_r|$ times, each contributing $\operatorname{sgn}(a_r)$. Adding $v_r$ gives $\Lambda_r$. This verifies the layering conditions. [Lean source · Layering by absolute relative weights and closure by dominance](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicExists.lean&view=source&end=84#L72)

### L91 IsMatch.exists_isJointHarmonic

Use L72 to construct the row layering. The parameters still match after swapping the data. At a matched position $(r,c)$ the relative weights of the two sides are opposite, so the same layer indices occur after swapping. Exchange the order of the sign pair $(\varepsilon_r,\varepsilon'_c)$ to relabel the same positions as a column layering. Apply L60 to the resulting product of minors. It is nonzero, harmonic on both sides, and has the lowest compact-type weight on each side. With the given matching, this is the required joint harmonic polynomial. [Opposite relative weights at a matched pair](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean#l80-ismatchlowestktype_sub_vacuumweight_eq_neg) · [Lean source · Aligning the swapped layers and applying the product-of-minors lemma](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicExists.lean&view=source&end=93#L86)
