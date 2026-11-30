# 用四元轨道确定 Gauss 和的符号

### L11 eq_one_of_orbits

设 $X$ 为有限加法交换群，$2x=0$ 只有零解。设 $f^2(x)=-x$，$F:X\to\mathbb C$ 为 $f$ 不变的单位根值函数，且 $F(0)=1$。记 $S=\sum_{x\in X}F(x)$，假设 $S$ 为实数。给定整数 $r\equiv1\pmod4$，若 $|c|=1$ 且 $c r^a=S r^b$，要证 $c=1$。 [Lean 源码 · 四元轨道引理的条件与结论](/?file=src%2FLib%2FWeil%2FConstruction%2FGaussSumSign.lean&view=source&end=14#L8)

由 $f^2=-1$ 得 $f^4=1$。若一个点的轨道长度小于 $4$，它被 $f^2$ 固定，故 $x=-x$，只能是零点。因此零点是单点轨道，其他轨道都为 $\{x,f(x),-x,-f(x)\}$。$F$ 在各轨道常值，所以

$$
S=1+4A,\qquad
A=\sum_{\text{非零轨道 }O}F(x_O).
$$

$A$ 是代数整数，因为每个单位根都是代数整数。另一方面 $r$ 非零而 $S$ 实，等式给出 $c$ 实。若 $c=-1$，代入得到

$$
r^b A=-\frac{r^a+r^b}{4}.
$$

左侧为代数整数，右侧为有理数，故右侧必是整数。但 $r^a+r^b\equiv2\pmod4$，矛盾。结合 $|c|=1$，只剩 $c=1$。 [Lean 源码 · 按轨道分组并用有理代数整数的整性排除负号](/?file=src%2FLib%2FWeil%2FConstruction%2FGaussSumSign.lean&view=source&end=24#L15)

[Lean 源码](/?file=src%2FLib%2FWeil%2FConstruction%2FGaussSumSign.lean&view=source&end=24#L11)
