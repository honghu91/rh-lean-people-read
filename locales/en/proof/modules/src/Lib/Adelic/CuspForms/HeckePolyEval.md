# Reciprocity between two normalizations of the Hecke polynomial

### L8 eval_heckePoly

Write $N=\#n$ and $q=q_w$. Expanding the evaluation of the polynomial and the definition of $\mathrm{heckePolyEval}$ gives, respectively
$$
\sum_{j=0}^N(-1)^j q^{\binom j2}t_j x^{N-j}
\quad\text{and}\quad
\sum_{j=0}^N(-x^{-1})^j q^{\binom j2}t_j.
$$
Since $x\ne0$ and $j\le N$, we have $x^N(-x^{-1})^j=(-1)^j x^{N-j}$. Distributing $x^N$ over the second sum gives term-by-term agreement with the first. [Definition of the Hecke polynomial](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean#l124-heckepoly) · [Definition of the reciprocal evaluation](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean#l162-heckepolyeval) [Lean source](/?file=src%2FLib%2FAdelic%2FCuspForms%2FHeckePolyEval.lean&view=source&end=10#L8)
