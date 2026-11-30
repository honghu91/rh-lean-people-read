# 提升链的单射性与 Gram 行列式分解

把 theta 提升和下降看成三角形中的线性箭头。本节只用带权方块、伴随关系及首箭头的单射性，将整条链的内积化为各行第一箭头的内积，分解其行列式。[怎样构造这些箭头](/proof/notes?file=src%2FNew%2FExchange%2FTriangleArrows.lean#l113-dataexists_istriangle)

### L20 IsTriangle

记节点空间为 $F_{i,n}$，提升 $a_{i,n}:F_{i,n}\to F_{i,n+1}$，下降 $d_{i,n}:F_{i,n+1}\to F_{i+1,n}$，公共空间的等距嵌入为 $j_i:V\to F_{i,0}$。为简化记号省略扭转参数。三角形假设包括以下关系。

- 单位标量的成本为零，乘积的成本至多相加。
- 对 $i+n+1<m$，有某个 $\beta$ 使 $w_n a_{i+1,n}d_{i,n}=\overline\beta^{-1}w_{n+2} d_{i,n+1}a_{i,n+1}$。在额外条件 $G$ 下，$\beta$ 的成本为一，并有成本为零的 $\lambda$。给定 $z$，可取伴随向量 $x$ 满足 $\langle a_{i,n+1}y,z\rangle=\langle y,x\rangle$，且 $\langle d_{i,n}x,u\rangle=\lambda\langle d_{i,n+1}z,a_{i+1,n}u\rangle$。
- 在首箭头处，$\langle z,a_{i,0}j_i y\rangle=\langle d_{i,0}z,j_{i+1}y\rangle$。复合 $d_{i,0}a_{i,0}j_i y$ 等于 $j_{i+1}v$，并满足 $v=0\Rightarrow y=0$。

[Lean 源码 · 三角形的全部假设](/?file=src%2FNew%2FExchange%2FTriangleNorms.lean&view=source&end=27#L18)

### L31 weightedChain

令 $C_{i,0}$ 为恒等，递归令 $C_{i,n+1}=w_n a_{i,n}C_{i,n}$。因此 $C_{i,n}$ 是第 $i$ 行上前 $n$ 个带权升箭头的复合，权重可随扭转参数变化。[Lean 源码 · 定义](/?file=src%2FNew%2FExchange%2FTriangleNorms.lean&view=source&end=31#L29)

### L36 IsTriangle.weightedChain_descent

假设每个 $w_n$ 非零。对 $i+n<m$，归纳构造 $\beta_n,\kappa_n$，使

$$
C_{i+1,n}d_{i,0}a_{i,0}y
=\frac{w_{n+1}}{w_1w_0\overline{\beta_n}}\,
d_{i,n}C_{i,n+1}y .
$$

在条件 $G$ 下还要求 $\kappa_n\beta_n$ 的成本至多为 $n$，且

$$
\langle z,a_{i,n}C_{i,n}j_i y\rangle
=\kappa_n\langle d_{i,n}z,C_{i+1,n}j_{i+1}y\rangle .
$$

当 $n=0$ 时取 $\beta_0=\kappa_0=1$。第一式是带权链的定义，第二式是首箭头伴随。归纳时，在第一式两边左乘 $w_n a_{i+1,n}$，用当前方块把 $a_{i+1,n}d_{i,n}$ 换成 $d_{i,n+1}a_{i,n+1}$。新权重 $w_{n+2}$ 出现，原来的 $w_{n+1}$ 消入 $C_{i,n+2}$，并把方块因子乘入 $\beta_n$。

第二式的归纳先把 $a_{i,n+1}$ 移到测试向量的伴随上，再用旧的第二式移动 $a_{i,n}C_{i,n}$。伴随方块的关系将 $d_{i,n}$ 的伴随向量配对换为带 $d_{i,n+1}z$ 的配对，原权 $w_n$ 正好并入 $C_{i+1,n+1}$。新伴随因子乘入 $\kappa_n$。方块给 $\beta$ 增加一单位成本，给 $\kappa$ 增加零成本，故成本界递增至 $n+1$。[Lean 源码 · 两个等式的同步归纳](/?file=src%2FNew%2FExchange%2FTriangleNorms.lean&view=source&end=43#L36)

### L47 IsTriangle.eq_zero_of_weightedChain

对链长归纳。长度零时 $C_{i,0}j_i=j_i$ 是等距嵌入。设 $C_{i,n+1}j_i y=0$，由 L36 的第一式，$C_{i+1,n}d_{i,0}a_{i,0}j_i y=0$。首箭头假设将中间向量写成 $j_{i+1}v$。因为 $i+1+n\le m$，归纳假设给 $v=0$，再由首箭头假设得 $y=0$。这证明每条合法的带权链在公共基空间上单射。[Lean 源码 · 逐行缩短链](/?file=src%2FNew%2FExchange%2FTriangleNorms.lean&view=source&end=50#L45)

### L54 IsTriangle.inner_weightedChain_eq

在 $G$ 下，给定 $s:U\to V$，并假设第一箭头的 Gram 配对由 $S_i:U\to U$ 表示，

$$
w_0\langle a_{i,0}j_i x,a_{i,0}j_i s(y)\rangle
=\langle x,s(S_i y)\rangle
\quad(x\in V,\ y\in U).
$$

对 $i+n=m$，目标是构造 $T_i$ 和成本至多为 $n^2$ 的标量 $\eta$，使

$$
\langle C_{i,n}j_i x,C_{i,n}j_i s(y)\rangle
=\eta\,\frac{w_0w_1^n}{w_n}\langle x,s(T_i y)\rangle,\qquad
\det T_i=\prod_{i\le k<m}\det S_k.
$$

长度零时取 $T_i=1$，由 $j_i$ 等距，等式成立。考虑长度 $n+1$，令 $A=C_{i,n+1}$、$B=C_{i+1,n}$。由首箭头关系，定义 $v_x$ 使 $j_{i+1}v_x=d_{i,0}a_{i,0}j_i x$。L36 的第二式把左侧化为

$$
w_n\kappa_n\langle d_{i,n}A j_i x,Bj_{i+1}s(y)\rangle .
$$

L36 的第一式给 $Bj_{i+1}v_x=w_{n+1}d_{i,n}A j_i x/(w_1w_0\overline{\beta_n})$。当 $\beta_n\ne0$，代回配对并对第一项取共轭系数，得到

$$
w_n\kappa_n\beta_n\,\frac{w_1w_0}{w_{n+1}}
\langle Bj_{i+1}v_x,Bj_{i+1}s(y)\rangle .
$$

当 $\beta_n=0$，第一式令 $Bj_{i+1}v_x=0$。由 L47 得 $v_x=0$，故 $x=0$，上述配对等式同样成立。[Lean 源码 · 方块伴随与零因子情形](/?file=src%2FNew%2FExchange%2FTriangleNorms.lean&view=source&end=66#L59)

最后对 $B$ 用归纳假设，再由首箭头伴随和 $S_i$ 的定义，有 $w_0\langle v_x,s(u)\rangle=\langle x,s(S_i u)\rangle$。合并权重后得到 $w_0w_1^{n+1}/w_{n+1}$，并取 $T_i=S_iT_{i+1}$。行列式的乘法给出所需乘积。新标量是旧标量与 $\kappa_n\beta_n$ 的积，成本至多 $n^2+n\le(n+1)^2$。[Lean 源码 · 合并 Gram 等式、成本和行列式](/?file=src%2FNew%2FExchange%2FTriangleNorms.lean&view=source&end=66#L54)
