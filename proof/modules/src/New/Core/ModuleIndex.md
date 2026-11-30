# 用重组矩阵控制子模指数

## 重组的基本运算

### L20 IndexDvd

设 $O$ 是交换环，$M,N$ 是 $O$ 模的子模。$\operatorname{IndexDvd}(M,N,z)$ 指对任意有限族 $(v_i)_{i=1}^n\subset M$，有方阵 $A\in O^{n\times n}$，其行列式整除 $z$，且每个 $\sum_j A_{ij}v_j$ 属于 $N$。定义也适用于 $n=0$。 [Lean 源码 · 指数整除定义](/?file=src%2FNew%2FCore%2FModuleIndex.lean&view=source&end=20#L17)

### L24 IndexDvd.comap

设 $f:U\to V$ 线性，$f(M')\subseteq M$，且对 $x\in M'$ 有 $f(x)\in N\Rightarrow x\in N'$。对族 $x_i\in M'$ 先在 $f(x_i)$ 上使用 $\operatorname{IndexDvd}(M,N,z)$ 选矩阵。矩阵应用于原族所得向量仍在 $M'$，其像由线性性在 $N$，故向量在 $N'$，行列式的整除界相同。 [Lean 源码 · 拉回重组](/?file=src%2FNew%2FCore%2FModuleIndex.lean&view=source&end=25#L22)

### L28 IndexDvd.of_le

若 $M\subseteq N$，每个族可用单位矩阵重组，所得族属于 $N$，行列式 $1$ 整除任意 $z$。 [Lean 源码 · 单位矩阵](/?file=src%2FNew%2FCore%2FModuleIndex.lean&view=source&end=28#L27)

### L31 IndexDvd.trans

给定 $\operatorname{IndexDvd}(M,N,z)$ 与 $\operatorname{IndexDvd}(N,P,a)$，对族 $v$ 先用矩阵 $A$ 重组到 $N$，再用 $B$ 重组到 $P$。总矩阵是 $BA$，其行列式是 $\det B\det A$，因而整除 $az=za$。 [Lean 源码 · 矩阵乘法与行列式](/?file=src%2FNew%2FCore%2FModuleIndex.lean&view=source&end=33#L30)

### L37 IndexDvd.map

设 $f:V\to U$ 线性、$M'\subseteq f(M)+N'$、$f(N)\subseteq N'$。将待重组的族 $v_i\in M'$ 分别写成 $f(x_i)+w_i$，其中 $x_i\in M$、$w_i\in N'$。用 $\operatorname{IndexDvd}(M,N,z)$ 重组 $x_i$，同一个矩阵作用于 $v_i$ 后，前一部分在 $f(N)\subseteq N'$，后一部分因 $N'$ 为子模也在 $N'$。因此推过去的指数仍整除 $z$。 [Lean 源码 · 在像与目标子模的和中展开](/?file=src%2FNew%2FCore%2FModuleIndex.lean&view=source&end=41#L35)

### L46 IndexDvd.sup

设 $s$ 是有限指标集，且 $\operatorname{IndexDvd}(M,f_i^{-1}(N'),z)$ 对每个 $i$ 成立。任取 $N'+\sum_{i\in s} f_i(M)$ 的有限族，将每个向量分解成 $N'$ 分量和各 $f_i(M)$ 分量。逐个处理 $i$，对当前的 $M$ 原像分量选矩阵，再让它作用于整个族。已处理的分量始终留在 $N'$，未处理的原像仍属于 $M$。最后所有分量都在 $N'$。矩阵行列式相乘，至多整除 $z^{|s|}$；空集使用单位矩阵。 [Lean 源码 · 对有限指标集归纳](/?file=src%2FNew%2FCore%2FModuleIndex.lean&view=source&end=48#L43)

### L50 IndexDvd.comp

设 $f(M)\subseteq M$。已知 $M$ 到 $f(M)+aM$ 的指数整除 $z$，并且 $M$ 到 $N+aM$ 的指数整除 $z'$。对第二条沿 $f$ 推前，将其应用于 $f(M)+aM$，因为 $f(N+aM)\subseteq f(N)+aM$。再和第一条复合，得到从 $M$ 到 $f(N)+aM$ 的指数整除 $zz'$。 [Lean 源码 · 先推前、再复合](/?file=src%2FNew%2FCore%2FModuleIndex.lean&view=source&end=51#L50)

## 算子的指数

### L55 HasType

给定缩放元素 $p\in O$、截断 $s$ 和上界 $c$，称线性算子 $T$ 满足 $\operatorname{HasType}(p,M,s,T,c)$，若 $T(M)\subseteq M$，且存在非负整数 $\ell\le c$，使 $\operatorname{IndexDvd}(M,T(M)+p^sM,p^\ell)$ 成立。它同时记录算子保持整模和模 $p^s$ 后的重组代价。 [Lean 源码 · 算子类型的两个条件](/?file=src%2FNew%2FCore%2FModuleIndex.lean&view=source&end=56#L53)

### L60 HasType.prod

称算子 $T$ 有上界 $c$ 的 `HasType`，若 $T(M)\subseteq M$，且有非负整数 $\ell\le c$，使 $M$ 到 $T(M)+z^sM$ 的指数整除 $z^\ell$。考虑列表中各 $T_i$ 都有上界 $t_i$ 的情形。空积为恒等映射，可取指数 $0$。逐个作用算子时，复合仍保持 $M$。用上一条的复合公式，取 $a=z^s$，相邻两次指数见证从 $z^{\ell_1}$、$z^{\ell_2}$ 合成 $z^{\ell_1+\ell_2}$。归纳得到列表乘积的指数上界 $\sum_i t_i$。 [Lean 源码 · 定义、列表归纳与复合引理](/?file=src%2FNew%2FCore%2FModuleIndex.lean&view=source&end=64#L53)

### L68 IndexDvd.of_det_dvd

**命题。** 设 $O$ 是赋值整环，$A$ 是 $O^d$ 上的方阵，$\det A\mid z$，且 $A(O^d)\subseteq N$。则从 $O^d$ 到 $N$ 的指数整除 $z$。

**证明。** 若 $z=0$，用零矩阵即可。否则 $\det A\ne0$。由于赋值环中任意两元素的整除关系可比较，可以选一个整除其余元素的非零主元，以可逆的行、列运算消去该行、列的其余元。归纳将 $A$ 对角化为 $\mathrm{diag}(a_1,\ldots,a_d)$；其对角元乘积与 $\det A$ 相差一个单位。沿相应的可逆坐标变换，可以假设 $A$ 已对角化。

对一组待重组的向量，依次强制第 $i$ 个坐标可被 $a_i$ 整除。若这一坐标在每个向量上已可被 $a_i$ 整除，保留原族。否则取该坐标中整除其余坐标及 $a_i$ 的非零主元 $x$。用其他向量减去主元所在向量的相应倍数，使其他向量的该坐标为 $0$，再把主元向量乘 $a_i/x$。这次矩阵重组的行列式整除 $a_i$，而前面已得到的坐标整除关系因重组的系数在 $O$ 内而保留。最后所有向量都在 $A(O^d)\subseteq N$，总行列式整除 $\prod_i a_i$，从而整除 $z$。Lean 用块矩阵的 Hermite 消元完成这些重组。 [Lean 源码 · 在赋值环使用块矩阵消元](/?file=src%2FNew%2FCore%2FModuleIndex.lean&view=source&end=73#L66)
