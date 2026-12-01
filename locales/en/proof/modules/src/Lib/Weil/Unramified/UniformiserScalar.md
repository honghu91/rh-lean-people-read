# Value of a Weil character on a uniformizer

### L10 AutChar.frobValue

Let $n$ be the rank, $q_w$ the cardinality of the residue field, and $\varpi_w$ the chosen uniformizer. From the Weil splitting character $\upsilon$ and the automorphic character $a$, form $\chi(x)=a(x/\bar x)\upsilon(x)^{-n}$. Define the following scalar.

$$
\operatorname{frobValue}(a,n,w)=\chi(\varpi_w)(\sqrt{q_w})^{n}.
$$

Evaluate $\varpi_w$ by embedding it as a local idèle whose other components are $1$. [Lean source · Evaluate at the uniformizer and multiply by the residue-field factor](/?file=src%2FLib%2FWeil%2FUnramified%2FUniformiserScalar.lean&view=source&end=11#L8)
