# Hecke class sums for the Weyl gauge and the Gram norm

Consider a setting in which the double coset space $\Gamma\backslash G/K$ is finite. Write $x_c$ for the representative of the class $c$ and put $m_c=|\operatorname{Aut}(x_c)|$. The class sum is $\sum_c m_c^{-1}f(x_c)$. Each $m_c$ is a positive integer.

### L20 weylGauge_classSum_le_one

Fix the point $g$ at which the gauge is evaluated. Let $A$ be a natural number divisible by each $m_c$, and suppose that $N_g(bf(x))\le1$ for every $x\in G$. The vectors satisfying $N_g(\xi)\le1$ contain zero and are closed under addition. Multiplying the class sum by $Ab$ gives

$$
(Ab)\operatorname{classSum}(f)=\sum_c (A/m_c)\, b f(x_c).
$$

Each $A/m_c$ is a natural number. Each term on the right is a repeated sum of an element of the closed unit ball of the gauge, and the whole sum still belongs to that ball. This gives $N_g((Ab)\operatorname{classSum}(f))\le1$. [The class sum lies in the additive submonoid after clearing denominators](/proof/notes?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean#l108-smul_classsum_mem) · [Weyl gauge bound for a finite sum](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean#l48-weylgauge_sum_le)

[Lean source](/?file=src%2FLib%2FAdelic%2FHecke%2FClassSumBounds.lean&view=source&end=24#L20)

### L26 sqrt_weylNormSq_classSum_le

Suppose that $\|\sigma f(x)\|_H\le B$ for every $x\in G$, where $\sigma\in\operatorname{Aut}(\mathbb C)$ and $\|\cdot\|_H$ denotes the Gram norm. As $\sigma$ fixes the rational numbers, we obtain

$$
\|\sigma\operatorname{classSum}(f)\|_H
\le \sum_c m_c^{-1}\|\sigma f(x_c)\|_H
\le \#(\Gamma\backslash G/K)B .
$$

The first inequality follows from the triangle inequality and homogeneity. The second uses $0<m_c^{-1}\le1$ and the nonnegativity of each term. [The triangle inequality for the Gram norm](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FClassReps.lean#l84-sqrt_weylnormsq_sum_le)

[Lean source](/?file=src%2FLib%2FAdelic%2FHecke%2FClassSumBounds.lean&view=source&end=29#L26)
