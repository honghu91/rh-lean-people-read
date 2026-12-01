# The tangent form of Nakayama's lemma

### L10 exists_mem_colon_of_tangent

Put $J=\ker x$, $M=J/I$, and $\mathfrak p=\ker o$. The ideal $J$ is finitely generated, as given by `ker_fG_of_surjective` in Lean. This also follows from choosing finitely many $V$-algebra generators $a_i$ of $S$. The elements $a_i-\iota(x(a_i))$ generate $J$, with $\iota:V\to S$ the structure map and the section property for x. Thus $M$ is a finite $S$-module with $\operatorname{Ann}_S(M)=I:J$.

Suppose for contradiction that every $b\in I:J$ belongs to $\mathfrak p$. The support criterion for a finite module gives $\mathfrak p$ in the support of $M$. By the residue-field tensor criterion, $M\otimes_S\kappa(\mathfrak p)$ is nonzero, and remains nonzero after extending scalars to $k$. A nonzero linear functional on this $k$-vector space gives a nonzero $S$-linear map $\lambda:M\to k$, with $S$ acting on $k$ through $o$.

Set $d(s)=\lambda(s-\iota(x(s))\bmod I)$. Expand $st-\iota(x(st))$ and use $o(\iota(x(s)))=o(s)$ to obtain $d(st)=o(s)d(t)+o(t)d(s)$. Also, $d$ is additive and vanishes on $V$. Thus $w(s)=o(s)+\varepsilon d(s)$ defines a $V$-algebra map with first component $o$. Since $I\subseteq J$ and $\lambda$ is defined on $J/I$, the map $w$ kills $I$. The hypothesis on dual-number lifts then forces $d$ to vanish identically. For $s\in J$, we have $d(s)=\lambda(s\bmod I)$, and these classes exhaust $M$. This contradicts $\lambda\ne0$ and gives the desired $b$. [Lean source](/?file=src%2FLib%2FGeneral%2FAlgebra%2FTangentNakayama.lean&view=source&end=25#L10)
