# Base change of norm-one characters and Hecke L-functions

Let $E$ be a CM field. Write the two complex embeddings at each archimedean place $w$ as $\Phi_w,\bar\Phi_w$. The base change of a character $\nu$ of the rank-one unitary group sends an idele $x$ to $\nu(x/\bar x)$. The partial $L$-function removes the Euler factors at the places in $S$ and at their conjugates. [Definition of the partial $L$-function](#l51-autcharl)

On local units at a split place, base change can be computed from the tame character there. For the restriction of the splitting character to $U(1)$, both the weight and base change can be evaluated directly. [Local values of the base-changed character](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean#l34-autcharhasweightbasechange_finpart_locidele) · [Base change of the splitting character](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean#l62-weildatabasechange_upsilonu1)

## From unitary type to algebraic infinity type

### L24 IsHeckeOfType.toAlgebraic

Suppose the finite idele character $\psi$ has type $m(\Phi_w)-m(\bar\Phi_w)$ and that $m(\Phi_w)+m(\bar\Phi_w)=k$ is independent of $w$. Put $\widetilde\psi=\psi|\cdot|_f^{k/2}$. The intersection of the kernel of $\psi$ with the finite unit idele group is an open subgroup. The norm factor is $1$ there, so $\widetilde\psi$ has open kernel.

To check the principal idele condition for $x\in E^\times$, write $z_w=\Phi_w(x)=r_w u_w$, where $r_w=|z_w|$ and $|u_w|=1$. The global product formula gives $|x|_f^{k/2}=\prod_w r_w^{-k}$. By the type of $\psi$,

$$
\widetilde\psi(x)=\prod_w r_w^{-k}u_w^{-(m(\Phi_w)-m(\bar\Phi_w))}
=\prod_w z_w^{-m(\Phi_w)}\,\bar z_w^{-m(\bar\Phi_w)}.
$$

This is the required identity on principal ideles for infinity type $m$. [Lean source · Open kernel and the identity on principal ideles](/?file=src%2FLib%2FClassField%2FHeckeL%2FAutCharLFunction.lean&view=source&end=30#L22)

### L32 IsHeckeOfType.toAlgebraic_locIdele

On the local idele with component $x$ at $w$ and identity components elsewhere, the finite norm is $|x|_w=q_w^{-v_w(x)}$, where $v_w(\pi_w)=1$. The added factor is $(\sqrt{q_w})^{-k v_w(x)}$. Multiply this by the value of the original character on that idele to get the local formula. [Lean source · Computing the finite norm from the local absolute value](/?file=src%2FLib%2FClassField%2FHeckeL%2FAutCharLFunction.lean&view=source&end=34#L32)

### L40 HeckeChar.isHeckeOfType_finPart

Suppose the archimedean part of the Hecke character $\chi$ at $z$ is $\prod_w(z_w/|z_w|)^{n_w}$. The finite idele group has a neighborhood basis of open subgroups at the identity, and a sufficiently small arc around the identity in the unit circle contains only the trivial subgroup. By continuity some open subgroup maps into that arc under the finite part, so its image is $1$. Hence the finite part has open kernel. For $x\in E^\times$, the Hecke character takes value $1$ on the principal idele. This idele is the product of its finite and archimedean parts, so the finite value is the inverse of the archimedean value. These are the conditions for type $n$. [Lean source · Local triviality and the principal idele identity](/?file=src%2FLib%2FClassField%2FHeckeL%2FAutCharLFunction.lean&view=source&end=44#L38)

### L46 WeilData.charUnramifiedAt_upsilon

The finite local value of the splitting character $\upsilon$ at $w$ is a power of its value on a uniformizer, with exponent given by valuation. Units have valuation zero, giving value $1$ and hence unramifiedness. [Lean source · Substituting zero valuation for local units](/?file=src%2FLib%2FClassField%2FHeckeL%2FAutCharLFunction.lean&view=source&end=47#L46)

## Type and nonvanishing after base change

### L58 AutChar.HasWeight.baseChange_apply_inf

At an archimedean place, $z_w/\bar z_w=(z_w/|z_w|)^2$. If $\nu$ has weight $e_w$, substitution in the archimedean formula for $\nu$ gives $\prod_w(z_w/|z_w|)^{2e_w}$. [Lean source · Doubling the exponents of the unit circle coordinates](/?file=src%2FLib%2FClassField%2FHeckeL%2FAutCharLFunction.lean&view=source&end=59#L58)

### L63 AutChar.HasWeight.isHeckeOfType

Apply `isHeckeOfType_finPart` to the archimedean formula of the preceding result. The finite part of the base change therefore has type $2e$. [Lean source · Applying the criterion for the type](/?file=src%2FLib%2FClassField%2FHeckeL%2FAutCharLFunction.lean&view=source&end=64#L61)

### L68 AutChar.HasWeight.L_ne_zero

If $e\ne0$, the square of the finite part of the base change has type $4e\ne0$, so this square is a nontrivial character. The set $S$ is finite, and so is its closure under conjugation. Apply the Hecke Euler product nonvanishing criterion to obtain nonvanishing of the partial $L$-function at every real $s\ge1$. [A character of nonzero type is nontrivial](/proof/notes?file=src%2FLib%2FClassField%2FHeckeL%2FHeckeContinuation.lean#l49-isheckeoftypene_one) · [Nonvanishing criterion for the Hecke Euler product](/proof/notes?file=src%2FLib%2FClassField%2FHeckeL%2FHeckeContinuation.lean#l184-isheckeoftypeeulerprod_ne_zero) · [Lean source · Using the nonzero type of the square](/?file=src%2FLib%2FClassField%2FHeckeL%2FAutCharLFunction.lean&view=source&end=69#L66)

### L73 AutChar.HasWeight.charUnramifiedAt

Suppose $\psi_w$ and $\psi_{\bar w}$ are both trivial. Let $x$ be a local unit placed at $w$. The quotient $x/\bar x$ has identity components away from $w,\bar w$ and integral unit components there. By the local base change formula, the value of $\nu$ on this quotient is given by the corresponding tame character values, all equal to $1$. The base change is thus unramified at $w$. [Base change formula on local units](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean#l21-autcharhasweightexists_basechange_finpart_locidele) · [Lean source · Evaluating the tame parts on local units](/?file=src%2FLib%2FClassField%2FHeckeL%2FAutCharLFunction.lean&view=source&end=74#L71)

### L78 AutChar.HasWeight.atUnif_star

Conjugation takes a uniformizer at $w$ to one at $\bar w$. It differs from the chosen uniformizer at $\bar w$ by a local unit, which does not change the unramified character value. Since $\nu(\bar x/x)=\nu(x/\bar x)^{-1}$, the base change values at the two chosen uniformizers are inverse. [Lean source · Conjugating the local idele and canceling the unit difference](/?file=src%2FLib%2FClassField%2FHeckeL%2FAutCharLFunction.lean&view=source&end=82#L76)

## Constructing the specified algebraic infinity type

### L88 AutChar.HasWeight.toAlgebraic

Let $k,j$ be integers. Start with $\nu(x/\bar x)\upsilon(x)^{-k}$. Base change contributes unit-circle exponent $2e_w$ and $\upsilon^{-k}$ contributes $-k$, giving exponent $2e_w-k$. Take $m(\Phi_w)=j+e_w-k$ and $m(\bar\Phi_w)=j-e_w$. Their difference is $2e_w-k$ and their sum is $2j-k$. The earlier unitary-to-algebraic construction multiplies the finite norm to the power $j-k/2$ and gives the algebraic Hecke character of the specified infinity type. [Lean source · The sums and differences of the desired infinity type](/?file=src%2FLib%2FClassField%2FHeckeL%2FAutCharLFunction.lean&view=source&end=91#L86)

### L93 AutChar.HasWeight.charUnramifiedAt_toAlgebraic

On local units at $w$, the base change has value $1$ because $\psi_w,\psi_{\bar w}$ are trivial. The splitting character is unramified, so each integer power has value $1$. The finite norm is also $1$. The product character is therefore unramified at $w$. [Lean source · Each factor has value one on local units](/?file=src%2FLib%2FClassField%2FHeckeL%2FAutCharLFunction.lean&view=source&end=94#L93)

## The L-function with specified Euler factors removed

### L51 AutChar.L

Base change $\nu$ to the Hecke character $x\mapsto\nu(x/\bar x)$ and take its finite part. Form the Hecke coefficients for that finite part with the factors at $S\cup\bar S$ omitted, then use them in `eulerProd`. [Hecke coefficients with the specified factors omitted](/proof/notes?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean#l120-heckecoeff) · [Definition of the Euler product](/proof/notes?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean#l124-eulerprod) · [Lean source](/?file=src%2FLib%2FClassField%2FHeckeL%2FAutCharLFunction.lean&view=source#L51)
