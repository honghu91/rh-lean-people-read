# Harish–Chandra parameters, highest-weight coefficients, and formal degrees

Let $N$ be the rank, let $e_\tau$ be the determinant twist exponent, and let $\kappa_\tau(h)$ count the columns of height $h$. The parameter $l$ is normalized to twice the Harish–Chandra parameter. On the definite group, the matrix coefficient of the highest-weight vector is given by the principal minors for the lowest compact type. Schur orthogonality computes the formal degree. [Proof of Schur orthogonality](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean#l94-schur_orthogonality)

Decreasing rank order determines the evaluation point for the highest-weight vector. [Definitions of the highest-weight vector and its parameter](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean#l33-highestvector)

### L16 hcParameter_strictAnti

Fix an infinite place and write

$$
H(p)=2\left(e+\sum_{p<h<N}\kappa(h)\right)+N-1-2p .
$$

Passing from $p$ to $p+1$ removes the nonnegative term $\kappa(p+1)$ from the sum if it is present. When $p+1\ge N$ the sum is unchanged. The remaining linear term decreases by $2$, so the sequence is strictly decreasing. [Lean source · Check the strict inequality at consecutive positions](/?file=src%2FLib%2FAdelic%2FCuspForms%2FWeightParameter.lean&view=source&end=17#L16)

### L19 isHCParam_hcParameter

Number the basis indices from $0$ to $N-1$ and assign the values $H(p)$ using these numbers. By L16, this assignment is injective. Each value comes from a valid parameter position by definition, giving the Harish–Chandra parameter condition. [Lean source · Pull the sequence back along an enumeration of the finite set](/?file=src%2FLib%2FAdelic%2FCuspForms%2FWeightParameter.lean&view=source&end=21#L19)

### L25 hcParameter_eq_of_steps

For $p+1<N$ we have $H(p)-H(p+1)=2\kappa(p+1)+2$. If the integer sequence $L$ has the same consecutive differences, then $L-H$ is constant on the valid positions. Equality at one such position gives equality for every $p<N$. [Lean source · Use induction to make the difference constant](/?file=src%2FLib%2FAdelic%2FCuspForms%2FWeightParameter.lean&view=source&end=27#L23)

### L32 highestVector_cyclic

Suppose the parameters are injective at every place. The highest-weight vector $v^+$ satisfies $\langle v^+,v^+\rangle=1$. Schur orthogonality gives

$$
\int f(\rho(x)v^+)\,\langle v^+,\rho(x^{-1})u\rangle\,dx
=D^{-1}f(u).
$$

If $f$ vanishes on the whole orbit of the highest-weight vector, the first factor is identically zero. If $u$ is orthogonal to the highest-weight vector after every group action, the second factor is identically zero. Either condition implies $f(u)=0$, since the dimension $D$ is nonzero. [Lean source · Apply Schur orthogonality to either orbit-vanishing condition](/?file=src%2FLib%2FAdelic%2FCuspForms%2FWeightParameter.lean&view=source&end=36#L29)

### L40 IsHCParam.eq_hcParameter

The parameter condition gives a position $p(i)<N$ for each basis index $i$ with $l_i=H(p(i))$. Injectivity of $l$ and strict decrease of $H$ make the position map a bijection between a set of $N$ elements and $\{0,\ldots,N-1\}$. Also $l_j>l_i$ exactly when $p(j)<p(i)$, so precisely $p(i)$ values are larger. Thus $p(i)$ is its position in decreasing order. [Lean source · Count the larger values by strict ordering](/?file=src%2FLib%2FAdelic%2FCuspForms%2FWeightParameter.lean&view=source&end=43#L40)

### L45 IsHCParam.exists_decrPosition_eq

For $q<N$, take the index $i$ at position $q$ in the decreasing order bijection. L40 gives $l_i=H(q)$. If $x<l_i$, the indices satisfying $l_k>x$ include all $q$ indices strictly above $l_i$ and also $i$. Their number is therefore strictly greater than $q$. [Lean source · Choose the desired position and compare cardinalities](/?file=src%2FLib%2FAdelic%2FCuspForms%2FWeightParameter.lean&view=source&end=48#L45)

### L50 IsHCParam.hasGap

The parameter condition already gives injectivity. By L40 and the formula for $H(p)$, the number $l_i+(N-1)$ is even. All signs equal $1$, so the condition on gaps between opposite signs is vacuous. The parameter therefore satisfies the gap condition for every prescribed $c$. [Lean source · Check injectivity and parity for definite signs](/?file=src%2FLib%2FAdelic%2FCuspForms%2FWeightParameter.lean&view=source#L50)

### L54 IsHCParam.lowestKType_eq

All roots of the definite group are compact. In the coordinate at decreasing position $p$, twice the half-sum of positive roots equals $N-1-2p$. The lowest compact type has weight $\lambda+\rho-2\rho_c$, and here $\rho_c=\rho$. Thus it is

$$
\frac{l_i-(N-1-2p)}2=e+\sum_{p<h<N}\kappa(h).
$$

The parity of the parameter makes this division by $2$ exact. [Lean source · Evaluate the root sum and substitute the parameter](/?file=src%2FLib%2FAdelic%2FCuspForms%2FWeightParameter.lean&view=source&end=56#L52)

### L61 IsHCParam.gramForm_conjWeylRep_eq_dsCoeff

Compute the Gram matrix coefficient of the highest-weight vector using the decreasing order at each place. Conjugation fixes the highest-weight vector, and the conjugate Weyl representation applies the Weyl representation to the entrywise conjugate matrix. The principal-minor product formula expresses its coefficient as the conjugate of the product at the lowest compact weight. L54 identifies that weight, and the compact-group formula for the discrete series coefficient gives the corresponding product. Thus

$$
\langle v^+,\rho(x)v^+\rangle
=\prod_\tau\overline{\psi_{l_\tau}(x_\tau)} .
$$

[Lean source · Match the weight minors and the compact-group coefficient](/?file=src%2FLib%2FAdelic%2FCuspForms%2FWeightParameter.lean&view=source&end=66#L58) · [Weight-minor formula for the Weyl coefficient](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean#l78-weylrep_coeff_eq_prod_weightminors)

### L71 IsHCParam.prod_formalDegree

Apply Schur orthogonality with every vector equal to $v^+$ and the functional $\langle v^+,\cdot\rangle$. The representation preserves the Gram form, and the norm of $v^+$ equals $1$. This gives

$$
\int\!|\langle v^+,\rho(x)v^+\rangle|^2\,dx=D^{-1}.
$$

By L61, the integrand is the product of the local $|\psi_{l_\tau}|^2$. Product Haar measure separates the integral into the local integrals. The reciprocal of each local integral is its formal degree, so the product of formal degrees equals $D$. [Lean source · Factor the Schur integral and take reciprocals](/?file=src%2FLib%2FAdelic%2FCuspForms%2FWeightParameter.lean&view=source&end=75#L68)
