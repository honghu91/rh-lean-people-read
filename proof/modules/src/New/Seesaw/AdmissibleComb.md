# 可容许有限组合的分母、支撑和大小

### L12 IsAdmissibleComb

设 $z=\sum_x r_x v_x$，系数 $r_x\in\mathbb C$ 只有有限多个非零。对给定集合 $A$、模数 $q$、分母参数 $d$、条件 $p$ 和大小参数 $B$，可容许性要求 $\operatorname{supp}r\subseteq A$，每个 $d r_x$ 在 $q$ 外整，并且当 $p$ 成立时，对每个 $\sigma\in\operatorname{Aut}(\mathbb C)$ 有 $\sum_x|\sigma(r_x)|\le B$。 [三条系数条件](/proof/notes?file=src%2FNew%2FSeesaw%2FLatticeAndTorsionDefs.lean#l35-isadmissiblecoeffs) · [Lean 源码 · 可容许组合的定义](/?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean&view=source&end=13#L10)

## 有限和与复合替换

### L20 IsAdmissibleComb.of_sum

设有限集 $S$ 上的系数为 $c_x$，每个 $d c_x$ 在模数外整，且在启用大小条件时满足 $\sum_{x\in S}|\sigma(c_x)|\le B$。令 $r_x=c_x$ 对 $x\in S$ 成立，其余取零。零系数整且不贡献大小，因此该系数族给出可容许组合。 [Lean 源码 · 将有限集上的系数以零扩张](/?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean&view=source&end=22#L20)

### L24 IsAdmissibleComb.single

若 $x\in A$，给 $v_x$ 的系数取 $1$，其余取零。$d$ 是自然数，故 $d\cdot1$ 在 $q$ 外整。每个复自同构固定 $1$，所以大小为 $1$。 [Lean 源码 · 单项组合](/?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean&view=source&end=25#L24)

### L32 IsAdmissibleComb.bind

设 $z=\sum_x c_x v_x$ 有分母参数 $d$、大小参数 $B$，且每个相关的 $v_x=\sum_y r_{x,y}v'_y$ 有分母参数 $d'$、大小参数 $B'$。代入后按 $y$ 合并，得到新系数 $t_y=\sum_x c_x r_{x,y}$。这些 $y$ 落在新的允许集合中。若 $e=kdd'$，则

$$
e t_y=\sum_x k\,(d c_x)(d'r_{x,y}).
$$

右侧逐项在 $q$ 外整，且层外整元构成子环，所以新分母参数 $e$ 满足整性条件。 [Lean 源码 · 合并系数并从 $dd'\mid e$ 得到整性](/?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean&view=source&end=37#L29)

当 $p$ 成立时，对任一 $\sigma$，用三角不等式交换有限求和的次序，得到

$$
\sum_y|\sigma(t_y)|
\le\sum_x|\sigma(c_x)|\sum_y|\sigma(r_{x,y})|
\le B\,|B'|.
$$

因此任一 $C\ge B\,|B'|$ 可用作新大小参数。 [Lean 源码 · 对合并后的系数使用三角不等式，再逐个代入内层大小界](/?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean&view=source&end=40#L38)

[Lean 源码](/?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean&view=source&end=40#L32)

### L42 IsAdmissibleComb.map

若 $L$ 为复线性映射，则 $Lz=\sum_x r_x L(v_x)$。复用原系数，所以支撑、整性和大小条件都成立。 [Lean 源码 · 把线性映射移入有限和](/?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean&view=source#L42)

### L44 IsAdmissibleComb.smul

若 $c$ 在 $q$ 外整，且当 $p$ 成立时对所有 $\sigma$ 有 $|\sigma(c)|\le1$，则 $cz$ 的系数可取 $c r_x$。因为 $d(c r_x)=c(d r_x)$，整性保持，支撑只能缩小，而大小之和至多乘以 $1$。在 Lean 中也可先应用标量线性映射，再把每个 $c v_x$ 替换成以 $c$ 为系数的单项组合。 [Lean 源码 · 用线性映射和单项替换实现乘标量](/?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean&view=source&end=46#L44)

### L48 IsAdmissibleComb.smul_of_eq_zero_or_isOfFinOrder

若 $\zeta=0$，所有嵌入下的绝对值均为 $0$。若 $\zeta$ 是有限阶元，则存在正整数 $k$ 使 $\zeta^k=1$。任一复或 $\ell$ 进嵌入都保持此等式，取绝对值可知 $\zeta$ 的像的模为 $1$。两种情况都满足上一条的层外整性和大小条件，因此乘以 $\zeta$ 保留各参数。 [Lean 源码 · 用有限阶性质同时控制复模和局部模](/?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean&view=source&end=50#L48)

### L52 IsAdmissibleComb.of_eq_isOfFinOrder_smul

若每个允许的 $v_x$ 可写为某个 $\zeta_x v'_{y_x}$，其中 $y_x$ 在新允许集合中且 $\zeta_x$ 有限阶，则这是分母参数和大小均为 $1$ 的单项组合。把它逐项代入原组合，用复合公式，分母与大小仍为 $d,B$。 [Lean 源码 · 用有限阶系数的单项组合替换生成元](/?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean&view=source&end=54#L52)

### L56 IsAdmissibleComb.map_bilinear

设 $z=\sum_x r_xv_x$、$z'=\sum_y t_yv'_y$，$b$ 是复双线性映射。则

$$
b(z,z')=\sum_{x,y}r_x t_y\, b(v_x,v'_y).
$$

支撑在允许集合的直积中。$(dd')r_x t_y=(d r_x)(d't_y)$ 在 $q$ 外整。对每个复自同构，双和的绝对值之和是 $\sum_x|\sigma(r_x)|\sum_y|\sigma(t_y)|$，所以当 $p$ 成立时至多 $B|B'|$。 [Lean 源码 · 依次在双线性映射的两项展开组合](/?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean&view=source&end=59#L56)

## 传递到局部模与张量链

### L64 IsAdmissibleComb.smul_mem

固定 $\ell\nmid q$ 和嵌入 $\iota$。设 $M$ 是复向量空间中的 $\iota^{-1}(\mathcal O_{\mathbb C_\ell})$ 子模，含有每个允许的 $v_x$。因为 $d r_x$ 在 $q$ 外整，所以对于此 $\iota$，它属于标量子环。于是 $dz=\sum_x (d r_x)v_x$ 的每一项及整个有限和都在 $M$ 中。 [Lean 源码 · 用系数的局部整性将清分母的和送入子模](/?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean&view=source&end=67#L61)

### L71 IsAdmissibleComb.pure

设链的每个 $f_i$ 都可用一对指标 $(y_{2i},y_{2i+1})$ 的生成元作可容许组合，分母参数 $d$、大小参数 $B$。对张量长度 $m$ 归纳。空张量用系数 $1$ 表示，选所有指标为加法子群的零元。归纳时，用双线性公式将长度 $m$ 的张量与 $f_m$ 张量，得到分母参数 $d^m d$、大小参数 $|B|^m|B|$。新增加的两个指标只替换原指标族的第 $2m,2m+1$ 项，保持已经使用的前 $2m$ 项，并且新两项仍属于各自的允许子群，故双线性展开得到的每项可以按同一个指标族记作长度 $m+1$ 的纯张量。于是得到总分母 $d^m$ 与总大小 $|B|^m$ 的断言。 [Lean 源码 · 对空张量和追加一对指标分别归纳](/?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean&view=source&end=77#L71)

### L79 IsAdmissibleComb.normUnit_smul

设 $d>0$，$z=\sum_x r_x(C v_x)$。先把系数换为 $d r_x$，于是 $\sum_x (d r_x)v_x$ 的分母参数为 $1$，大小至多为 $dB$。令 $u=\operatorname{normUnit}(aC/d)$。在复数域中，$\zeta=u(aC/d)$ 是规范化后的值，等于 $0$ 或 $1$。由

$$
u a z = \zeta\sum_x (d r_x)v_x
$$

和有限阶或零的标量不增加大小的结论，得到 $uaz$ 仍有分母参数 $1$、大小参数 $dB$。 [Lean 源码 · 将分母吸收入系数并用规范化单位吸收标量](/?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean&view=source&end=83#L79)
