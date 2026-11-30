# 两种 Hecke 多项式归一化

### L8 eval_heckePoly

令 $N=\#n$，$q=q_w$。展开多项式求值及 $\mathrm{heckePolyEval}$ 的定义。二者分别是
$$
\sum_{j=0}^N(-1)^j q^{\binom j2}t_j x^{N-j}
\quad\text{与}\quad
\sum_{j=0}^N(-x^{-1})^j q^{\binom j2}t_j.
$$
因为 $x\ne0$ 且 $j\le N$，有 $x^N(-x^{-1})^j=(-1)^j x^{N-j}$。将 $x^N$ 乘进第二个和式便逐项等于第一个。 [多项式定义](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean#l124-heckepoly) · [倒序求值定义](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean#l162-heckepolyeval) [Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FHeckePolyEval.lean&view=source&end=10#L8)
