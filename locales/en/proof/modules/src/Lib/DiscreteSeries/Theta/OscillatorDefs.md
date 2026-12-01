# Row and column oscillator actions, weights, and joint harmonicity

Index the variables by rows $r\in R$ and columns $c\in C$, with signatures $\varepsilon,\varepsilon'$ respectively. At a positive variable use $(A,B)=(X,\partial_X)$, and at a negative variable use $(A,B)=(-\partial_X,X)$. [Proof · The raising and lowering operators in the oscillator representation differential](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean#l23-hasderivat_realweil)

### L15 canonical_commutation

Multiplication and differentiation in different variables commute. In a single variable the product rule gives $\partial_X(XP)-X\partial_XP=P$. For positive sign this gives $[B,A]=I$ directly. For negative sign, $[X,-\partial_X]$ also equals $I$. Hence

$$
[A_a,A_b]=[B_a,B_b]=0,\qquad [B_a,A_b]=\delta_{ab}I .
$$

[Lean source · Check the canonical commutation relations by variable and sign](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=18#L14)

### L21 pairSign

With global sign $\sigma=\pm1$, take the variable at $(r,c)$ to have sign $\sigma\varepsilon_r\varepsilon'_c$. [Lean source · Define the variable signature as a product of signs](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=21#L20)

### L25 FockDualPair

The dual-pair data are the global sign $\sigma$, the integer row and column parameters $\gamma,\gamma'$ and a bijection from row-column pairs to the variable index set. [Lean source · Define the signatures, twists and variable indexing](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=25#L23)

### L29 FockDualPair.std

The standard data take $\sigma=1$ and index the variables by $R\times C$ itself. The row parameter is $\gamma$ and the column parameter is $\gamma'+|R|$. The shift on the column side comes from exchanging the order of the raising and lowering operators in the column action. [Proof · The shift by the number of rows in the column parameter](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean#l141-oscillatorpair_dettwist) · [Lean source · Define the standard dual-pair data](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=29#L27)

### L37 FockDualPair.swap

Exchange row and column indices and exchange $\gamma,\gamma'$, while replacing the global sign by $-\sigma$. The variables keep their names through the bijection that flips a new row-column pair and applies the original labeling. [Lean source · Exchange rows and columns and flip the global sign](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=37#L35)

### L40 FockDualPair.swap_swap

Applying the exchange of parameters, the flip of pairs and the sign reversal twice restores each field of the data. Thus the swap is an involution. [Lean source · Verify that two swaps restore all fields](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=40#L39)

### L43 FockDualPair.varSign

In row-column coordinates the sign of a variable is the product $\sigma\varepsilon_r\varepsilon'_c$ from L21. [Lean source · Read the sign from the dual-pair data](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=43#L42)

### L47 FockDualPair.η

For a variable index $i$, use the inverse of the variable bijection to recover $(r,c)$ and then take the sign from L43. This gives the sign function of the Fock polynomial space. [Lean source · Transport the row-column signs to the variable indices](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=47#L45)

### L51 FockDualPair.vacuumWeight

For a row of sign $s$, the vacuum weight is defined as $\gamma$ minus the number of negative variables in that row. On the constant polynomial $1$, a positive variable contributes zero under $A B=X\partial_X$, while a negative one contributes $-1$ under $A B=-\partial_X X$. The row character adds the constant $\gamma$. [Lean source · Compute the vacuum weight of a signed row](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=51#L49)

### L55 FockDualPair.relWeight

If $\Lambda_r$ is the weight in row $r$ of the lowest $K$-type of the Harish-Chandra parameter $l$, the relative weight is $\Lambda_r-\operatorname{vacuumWeight}(\varepsilon_r)$. [Lean source · Subtract the vacuum weight](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=55#L53)

### L58 FockDualPair.centredParam

Define the centered integer parameter $\xi_r=l_r-2\gamma+|C|$. For $l=2\lambda$ it equals $2(\lambda_r-\gamma+|C|/2)$. [Lean source · Define the centered parameter using the rank and twist](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=58#L57)

### L64 FockDualPair.oscRows

Let $s_{ab}=1$ when $\varepsilon_a=\varepsilon_b$ and take $\sigma$ otherwise. Define the action on a row matrix unit $E_{ab}$ by

$$
E_{ab}\longmapsto s_{ab}\sum_c A_{a,c}B_{b,c}+\gamma\delta_{ab}I.
$$

Extend linearly in matrix entries. Operators in different columns commute. Within one column, L15 gives commutator $\delta_{bd}A_a B_e-\delta_{ea}A_d B_b$ for the two quadratic operators, matching the matrix unit commutator $[E_{ab},E_{de}]$. The two surviving sign products are $s_{ae}$ and $s_{db}$, since only the parity of sign changes through the intermediate index matters. The scalar terms commute, and the bracket of matrices has trace zero, so the scalar part also respects the bracket. Thus the linear map is a Lie algebra action. [Lean source · Apply the canonical relations to matrix units](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=71#L62)

### L75 FockDualPair.fockLaplacian

Keep the terms of $\sum_c A_{a,c}B_{b,c}$ with negative variable $(a,c)$. If $\varepsilon_a\ne\varepsilon_b$, then $(b,c)$ is positive in these columns, and each term is $-\partial_{a,c}\partial_{b,c}$. This gives the row Laplacian. [Lean source · Keep the second derivative terms with negative first variable](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=76#L73)

### L80 FockDualPair.polarisation

For a given sign $s$, sum $X_{a,c}\partial_{b,c}\Phi$ over columns where $(b,c)$ has sign $s$. This polarization transfers one degree from row $b$ to row $a$ in the specified columns. [Lean source · Define polarization by filtering on variable sign](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=81#L78)

### L85 FockDualPair.IsMatchedPair

Write $\xi_r$ for the centered row parameter and $\xi'_c$ for the centered column parameter in the swapped data. The pair $(r,c)$ is matched when $\xi_r=-\xi'_c$ and $|\#R-\#C|<\sigma\varepsilon_r\varepsilon'_c\xi_r$. The inequality fixes the direction of the signed parameter and excludes the central interval. [Lean source · Specify opposite centered values and the signed threshold](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=86#L83)

### L90 FockDualPair.IsHarmonic

Row harmonicity requires $\partial_{a,c}\partial_{b,c}\Phi=0$ whenever the two rows in column $c$ have opposite signs. Over the complex numbers this means that no monomial uses both oppositely signed variables in that column. For a fixed pair, the mixed derivative of any monomial containing both variables is nonzero, and distinct such monomials have distinct derivative monomials. [Lean source · Require the second derivative to vanish for every opposite-sign pair in a column](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=90#L88)

### L94 FockDualPair.IsRowHarmonic

For each pair of opposite-sign rows $a,b$, require $\operatorname{fockLaplacian}(a,b)$ to annihilate $\Phi$. This is harmonicity for the operators summed over columns. [Lean source · Define the common kernel of the row Laplacians](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=94#L92)

### L99 FockDualPair.IsPreJointHarmonic

Require $\Phi\ne0$ and both the row and column Laplacian conditions. The row condition specifies a highest weight vector of the lowest $K$-type, and the column condition requires the compact raising operators to annihilate the vector. [Lean source · Define preliminary joint harmonicity](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=100#L96)

### L104 FockDualPair.IsJointHighest

Require $\Phi$ to be nonzero and harmonic for individual pairs of variables on each side, and to be a compact highest weight vector of row weight $\nu$ and column weight $\nu'$. Read the column condition using the swapped data. [Lean source · Specify a joint highest weight vector for both weights](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=105#L102)

### L111 FockDualPair.swap_oscRows_E

A variable of original sign $\eta_i$ has sign $-\eta_i$ after swapping. The definitions give swapped raising operator $-\eta_i B_i$ and lowering operator $\eta_i A_i$. For $(r,a),(r,b)$ in a fixed original row the product of signs is $\varepsilon'_a\varepsilon'_b$. Hence on a column matrix unit $E_{ab}$ the product of operators has sign $-\varepsilon'_a\varepsilon'_b$, and the swapped row coefficient on opposite signs is $-\sigma$. Combining the signs gives

$$
E_{ab}\longmapsto
-s_{ab}\sum_r B_{r,a}A_{r,b}+\gamma'\delta_{ab}I,
$$

Here $s_{ab}=1$ for equal column signs and $\sigma$ otherwise. [Lean source · Express the swapped operators in terms of the original signs](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=114#L107)

### L124 IsMatch

The parameters on both sides satisfy the gap condition with threshold $500(|R|+|C|)^3$. Each row either has a matched column or its centered value has absolute value strictly below $|R|-|C|$. The analogous condition for an unmatched column has bound $|C|-|R|$. Both rank differences are signed integers. [Lean source · Define the gap and the matched or residual alternatives](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=128#L121)

### L132 IsJointHarmonic

Joint harmonic data consist of matching parameters and the joint highest weight property of the polynomial. On each side the weight used is that of the lowest $K$-type of its parameter. [Lean source · Combine matching with the two lowest compact types](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean&view=source&end=133#L130)
