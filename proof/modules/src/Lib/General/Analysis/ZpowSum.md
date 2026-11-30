# 不同理想、Sobolev 边界估计与基础引理

## 不同理想和根判别式

### L15 differentIdeal_eq_span_of_dvd

设 $A$ 是 Dedekind 环，分式域为 $K$。写 $B=\mathcal O_L$、$\mathfrak D=\mathfrak D_{B/A}$，整元 $x\in B$ 生成 $L/K$。给定 $f\in A[X]$，假设 $f(x)=0$，令 $y=f'(x)$，并假设 $(y)\mid\mathfrak D$。令 $m$ 是 $x$ 的最小多项式。因为 $A$ 整闭，$m$ 在 $A[X]$ 中整除 $f$，写 $f=mg$，由求导得到 $f'(x)=m'(x)g(x)$。因此 $(y)\subseteq(m'(x))$。

记 $\mathfrak c$ 为阶 $A[x]$ 在 $B$ 中的导子。不同理想的导子公式给出 $(m'(x))=\mathfrak c\,\mathfrak D$，所以

$$
(y)\subseteq\mathfrak c\,\mathfrak D\subseteq\mathfrak D.
$$

而假设 $(y)\mid\mathfrak D$ 给出 $\mathfrak D\subseteq(y)$，故三者相等。不同理想非零，可消去 $\mathfrak D$ 得 $\mathfrak c=B$，这恰等价于 $A[x]=B$。同时 $\mathfrak D=(y)$，得到两个结论。 [Mathlib 源码 · 导子与不同理想的乘积公式](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/DedekindDomain/Different.lean#L638-L640) · [Lean 源码 · 最小多项式整除与理想消去](/?file=src%2FLib%2FGeneral%2FAnalysis%2FZpowSum.lean&view=source&end=25#L15)

### L28 ne_zero_of_differentIdeal_eq_span

数域的不同理想是非零理想。若其生成元 $x$ 为零，则它等于零理想 $(0)$，矛盾。 [Lean 源码 · 不同理想非零](/?file=src%2FLib%2FGeneral%2FAnalysis%2FZpowSum.lean&view=source&end=29#L27)

### L32 numInfPlaces

定义 $\operatorname{numInfPlaces}(K)$ 为 $K$ 的无穷位集合的基数。每个实位或复位各计一次。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAnalysis%2FZpowSum.lean&view=source#L32)

### L35 finrank_eq_two_mul_card_infinitePlace

数域的次数是所有无穷位的重数之和。全虚数域每个无穷位都对应一对共轭的复嵌入，重数为 $2$。因此次数等于无穷位数的两倍。 [Lean 源码 · 各无穷位重数之和](/?file=src%2FLib%2FGeneral%2FAnalysis%2FZpowSum.lean&view=source&end=36#L34)

### L39 rootDiscr_pos

根判别式定义为 $|\operatorname{disc}(K)|^{1/[K:\mathbb Q]}$。判别式非零，所以底数严格为正，所得根判别式也严格为正。 [Lean 源码 · 判别式非零与正底数的实幂](/?file=src%2FLib%2FGeneral%2FAnalysis%2FZpowSum.lean&view=source&end=39#L38)

### L41 abs_discr_eq_rootDiscr_pow

对全虚数域，令 $r$ 为无穷位数。由 $[K:\mathbb Q]=2r$，根判别式的 $2r$ 次幂就是判别式绝对值。将此幂写成 $(\operatorname{rd}(K)^r)^2$，即得公式。 [Lean 源码 · 代入次数和幂的复合公式](/?file=src%2FLib%2FGeneral%2FAnalysis%2FZpowSum.lean&view=source&end=43#L41)

### L47 dvd_differentIdeal_of_mem_sq

设 $p$ 是有理素数，且 $p\in P^2$，其中 $P$ 是 $\mathcal O_L$ 的整理想。于是 $P^2\mid p\mathcal O_L$。素理想扩张的不同理想整除定理说明，若 $P^e$ 整除有理素理想的扩张，则 $P^{e-1}$ 整除不同理想。取 $e=2$，得到 $P\mid\mathfrak D_{\mathcal O_L/\mathbb Z}$。 [Mathlib 源码 · 理想幂整除推出不同理想整除](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/RingTheory/DedekindDomain/Different.lean#L743-L745) · [Lean 源码 · 用 $e=2$ 应用整除定理](/?file=src%2FLib%2FGeneral%2FAnalysis%2FZpowSum.lean&view=source&end=49#L45)

## 区间与立方体角点的估计

### L53 sobolev_trace

设 $g$ 在 $[0,\varepsilon]$ 每点可微，$0<\varepsilon\le1$，且 $\|g'(t)\|\le b(t)$。令实函数 $F(t)=(t-\varepsilon)\|g(t)\|^2$。由连续性，$F([0,\varepsilon])$ 包含从 $-\varepsilon\|g(0)\|^2$ 到 $0$ 的区间。因此由一维的像测度不等式，

$$
\varepsilon\|g(0)\|^2\le |F([0,\varepsilon])|
\le\int_0^\varepsilon |F'(t)|\,dt.
$$

求导得到 $F'=\|g\|^2+2(t-\varepsilon)\operatorname{Re}\langle g,g'\rangle$，因而

$$
|F'|\le\|g\|^2+2\varepsilon\|g\|b
\le(1+\varepsilon)\|g\|^2+\varepsilon b^2
\le 2(\|g\|^2+b^2).
$$

代入后除以 $\varepsilon$ 得边界估计。使用非负积分，右端允许为无穷。 [Mathlib 源码 · 可微映射的像测度界](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/MeasureTheory/Function/Jacobian.lean#L897-L899) · [Lean 源码 · 介值、导数与平方界](/?file=src%2FLib%2FGeneral%2FAnalysis%2FZpowSum.lean&view=source&end=61#L51)

### L66 sobolev_chain

设 $D$ 是有限的立方体坐标集，$L$ 是有限的字母集，$\Omega$ 带有 s-有限测度。每个 $f_i$ 联合可测，且在 $\Omega$ 的同一个零测集之外，所有词和坐标在立方体上都满足声明中的逐坐标导数界。令 $0<\varepsilon\le1$。对坐标子集 $S\subseteq D$ 与词 $i$，令 $M(S,i)$ 表示 $\|f_i\|^2$ 在 $\Omega$ 及 $S$ 的各区间上作非负积分，其他坐标固定为 $0$。给定条件是当 $|i|\le|D|$ 时 $M(D,i)\le K$。

若 $j\in S$，固定其余坐标及一个满足导数条件的 $\omega$，将一维估计用于第 $j$ 个坐标。导数的平方用

$$
\left(\sum_{\ell\in L}\Lambda\,\|f_{\ell i}\|\right)^2
\le |L|\Lambda^2\sum_{\ell\in L}\|f_{\ell i}\|^2
$$

控制。再积其余坐标及 $\omega$，非负积分可以换序，于是

$$
M(S\setminus\{j\},i)\le
\frac{2}{\varepsilon}\left(
M(S,i)+|L|\Lambda^2\sum_{\ell\in L} M(S,\ell i)\right).
$$

所以若删去若干坐标后，所有长度不超过 $|S|$ 的词的积分都至多为 $B$，再删一个坐标后，所有长度不超过 $|S|-1$ 的词的积分都至多为 $\tfrac{2}{\varepsilon}(1+(|L|\Lambda)^2)B$。从 $S=D$ 开始迭代到空集。此时只需空词，得到角点处的积分界

$$
M(\varnothing,\varnothing)\le
\left(\frac{2}{\varepsilon}(1+(|L|\Lambda)^2)\right)^{|D|}K.
$$

[Lean 源码 · 固定其余坐标、应用一维界及 Cauchy–Schwarz](/?file=src%2FLib%2FGeneral%2FAnalysis%2FZpowSum.lean&view=source&end=80#L63)

## 有限生成代数与整数幂

### L84 nullstellensatz_exists_le_ker

设 $k$ 代数闭，$A$ 为有限生成 $k$-代数，$J$ 为真理想。取包含 $J$ 的极大理想 $\mathfrak m$。域 $A/\mathfrak m$ 仍是有限生成 $k$-代数。由 Zariski 引理，它是 $k$ 的有限代数扩张，故可作 $k$-代数映射到 $k$。将它与商映射复合，所得 $A\to k$ 的核包含 $J$。 [Lean 源码 · 取极大理想、剩余域有限性与代数闭提升](/?file=src%2FLib%2FGeneral%2FAnalysis%2FZpowSum.lean&view=source&end=88#L82)

### L90 zpow_sum_of_ne_zero

当 $s\ne0$ 时，任意整数 $a,b$ 都满足 $s^{a+b}=s^as^b$。对有限集归纳，空集给出 $1$，加入一个指标时应用这个等式，从而 $s^{\sum_i f(i)}=\prod_i s^{f(i)}$。 [Lean 源码 · 对有限指标集归纳](/?file=src%2FLib%2FGeneral%2FAnalysis%2FZpowSum.lean&view=source&end=91#L90)
