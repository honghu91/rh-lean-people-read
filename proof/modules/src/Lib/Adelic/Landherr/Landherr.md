# Hermitian 型的局部–整体原理

以下用 $A^*$ 表示共轭转置，下标 $\mathbb A$ 表示逐项嵌入 $E$ 的阿代尔。记 $D_s$ 为有理对角矩阵 $\operatorname{diag}(s_i)$，其中每个 $s_i\in\{1,-1\}$。源码的标准阿代尔型 $D$ 在无穷位等于 $D_s$，在有限位等于单位矩阵。除第一条外，设 CM 域 $E$ 满足稳定非分歧条件。 [标准阿代尔型与带标架空间](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l268-space)

### L20 exists_norm_eq_norm_one_add_mul

把 $1\times1$ 矩阵看成标量。给定阿代尔 $\sigma$，要找 $a,b$ 使 $b=1+\sigma a$ 且 $\bar a a=\bar b b$。在一个无穷位，若 $\sigma\ne1$，取 $a=b=(1-\sigma)^{-1}$。若 $\sigma=1$，取 $a=-1/2,b=1/2$。这给出无穷部分。

对有限部分 $x$，利用逐位赋值选择幂等元 $e$，使

$$
d=(1-e)(1+x)+e\,x(1-x)
$$

整除有限阿代尔环中的 $1+x$ 与 $x(1-x)$。写 $1+x=dp$、$x(1-x)=dq$。恒等式 $(2-x)(1+x)-x(1-x)=2$ 给 $d((2-x)p-q)=2$。$2$ 在有限阿代尔环内可逆，故 $d$ 可逆。取

$$
a=d^{-1}(xe+\bar e-1),\qquad b=d^{-1}(x\bar e+1-e).
$$

第二个括号减去 $x$ 乘第一个括号恰好等于 $d$，所以 $b=1+xa$。由 $e^2=e$ 和 $\bar e^2=\bar e$，两个括号分别乘上自身的共轭后，交叉项都为零，而且两者都等于 $x\bar x e\bar e+(1-e)(1-\bar e)$。乘以 $\bar d^{-1}d^{-1}$ 即得范数相等。合并无穷和有限分量即得两个所求阿代尔。 [逐位赋值选择共同生成元](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdelicModulus.lean#l27-isvaluationpair_ohat)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FLandherr%2FLandherr.lean&view=source&end=27#L20)

### L32 exists_form_eq_one

设 $K^*=K$，且 $z^*K_{\mathbb A}z=1$。写 $\langle u,v\rangle=u^*Kv$，$Q(u)=\langle u,u\rangle\in E^+$。对任意有限位点集 $T$，条件“各无穷位上 $Q$ 为正，且在 $T\cup\bar T$ 各处的赋值为 $1$”在阿代尔列向量空间中定义了 $z$ 的一个开邻域。由加法强逼近，可在这个邻域中找到有理列向量加上支撑在 $T\cup\bar T$ 外的有限阿代尔修正。修正在被规定的位点全为零，其共轭在那里也为零，所以有理列向量已经满足这些条件。 [矩阵的加法强逼近](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FMatrixApprox.lean#l41-denserange_rat_matrix_add)

先取 $T=\varnothing$ 得有理向量 $u$，使 $p=Q(u)$ 全正。这里 $E$ 的 CM 型的嵌入限制到 $E^+$ 后给出其所有实嵌入。特别地 $p\ne0$。令 $S$ 是 $p$ 不是局部单位的有限位点集，这是有限集。再对 $S$ 逼近，得有理向量 $v$，使 $q=Q(v)$ 在 $S\cup\bar S$ 的每一处是单位。置 $B=(\langle u,v\rangle+\langle v,u\rangle)/2\in E^+$，$\mu=pq-B^2$。两平方引理在 $E^+[J]/(J^2-\mu)$ 中给出

$$
(a_0+a_1J)^2+(b_0+b_1J)^2=p .
$$

比较常数项和 $J$ 项，得 $a_0^2+b_0^2+\mu(a_1^2+b_1^2)=p$ 及 $a_0a_1+b_0b_1=0$。二次代数始终有基 $1,J$，其中包括 $\mu=0$ 的情形。 [有限位的单位条件给出两平方和](/proof/notes?file=src%2FLib%2FAdelic%2FLandherr%2FSumOfTwoSquares.lean#l14-exists_sq_add_sq_quadraticalgebra) · [CM 型限制到实子域](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FCMNorms.lean#l28-bijective_cmtype_restrict)

取 $i^2=-1$ 且 $\bar i=-i$。令 $\alpha=a_0+ib_0$、$\beta=ia_1-b_1$。上述两式给 $\bar\alpha\alpha+\mu\bar\beta\beta=p$ 且 $\bar\alpha\beta=\bar\beta\alpha$。取 $v_0=v-(B/p)u$，则

$$
Q(v_0)=\frac{\mu}{p},\qquad
\langle u,v_0\rangle+\langle v_0,u\rangle=0 .
$$

对 $w=(\alpha/p)u+\beta v_0$ 展开 $Q(w)$ 时，两个交叉项因这两条共轭对称关系相消。剩下的值为 $(\bar\alpha\alpha+\mu\bar\beta\beta)/p=1$，于是 $w^*Kw=1$。 [稳定非分歧域中的平方根 $i$](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l235-stablyunramexists_i_c%E2%82%80)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FLandherr%2FLandherr.lean&view=source&end=50#L32)

### L57 exists_rat_frame_of_adelic

设 $J^*=J$，且阿代尔矩阵 $X$ 满足 $X^*J_{\mathbb A}X=\sum_{i\in I}s_iE_{ii}$。对有限集 $I$ 归纳，允许各步改变 $J,X$。$I=\varnothing$ 时取有理矩阵零。

设已证 $I$ 的结论，加入 $j\notin I$。写 $c=s_j$、$u=c e_j$，其中 $e_j$ 为第 $j$ 个标准列向量。由新对角等式，$(Xu)^*J_{\mathbb A}(Xu)=c$。对 $cJ$ 应用表示 $1$ 的结论，得到有理列向量 $w$，使 $w^*Jw=c$。在阿代尔上记

$$
P=uu^*,\qquad y=w^*J_{\mathbb A}X,\qquad
r=y(1-P),\qquad \sigma=yu .
$$

用等范数的标量引理取 $b=1+\sigma a$ 且 $\bar a a=\bar b b$。令 $Y=X(1-P+uar)$、$J'=J-cJww^*J$。由于 $u^*u=1$ 且 $X^*J_{\mathbb A}X$ 在 $u$ 上以 $c$ 作用，计算 $Y^*J_{\mathbb A}Y$ 时两个交叉项都为零。因此

$$
Y^*J_{\mathbb A}Y=\sum_{i\in I}s_iE_{ii}+c\,r^*\bar a a r,\qquad
w^*J_{\mathbb A}Y=b r .
$$

相减得到 $Y^*J'_{\mathbb A}Y=\sum_{i\in I}s_iE_{ii}$。$J'$ 是 Hermitian 矩阵，所以归纳假设给出有理矩阵 $A$，其对 $J'$ 的 Gram 矩阵正是这条对角线。令 $P_J=1-cww^*J$。由 $w^*Jw=c$ 有 $w^*JP_J=0$ 和 $P_J^*JP_J=J'$。于是有理矩阵 $P_JA+w e_j^*$ 的两个加项正交，对 $J$ 的 Gram 矩阵为 $\sum_{i\in I}s_iE_{ii}+cE_{jj}$，完成归纳。 [有理向量表示 $1$](#l32-exists_form_eq_one) · [阿代尔标量等范数](#l20-exists_norm_eq_norm_one_add_mul)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FLandherr%2FLandherr.lean&view=source&end=75#L57)

### L82 Space.landherr

设 $V,W$ 是同一符号列 $s$ 的带标架酉空间。令 $X_s$ 是符号标准空间的阿代尔标架，使 $X_s^*(D_s)_{\mathbb A}X_s=D$。对 $Y=V,W$，其标架 $x_Y$ 满足 $x_Y^*(J_Y)_{\mathbb A}x_Y=D$，故 $x_Y X_s^{-1}$ 对 $J_Y$ 的 Gram 矩阵为 $(D_s)_{\mathbb A}$。上一引理取全指标集，给出有理矩阵 $A_Y$ 使 $A_Y^*J_Y A_Y=D_s$。$D_s$ 可逆，取行列式知 $A_Y$ 也可逆。于是 $a=A_V A_W^{-1}$ 满足

$$
a^*J_V a=(A_W^{-1})^*D_s A_W^{-1}=J_W .
$$

[符号标准空间的标架](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean#l203-signedspace) · [从阿代尔标架得到有理标架](#l57-exists_rat_frame_of_adelic)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FLandherr%2FLandherr.lean&view=source&end=86#L82)

### L91 Space.exists_eq_move

取上一引理的 $a$，写 $g_0=x_V^{-1}a_{\mathbb A}x_W$。由两标架的 Gram 等式和 $a^*J_Va=J_W$，有 $g_0^*Dg_0=D$。令 $g$ 是与 $g_0$ 对应的阿代尔酉群元素，则 $x_W=a_{\mathbb A}^{-1}x_Vg_0$。对任意 $\gamma\in U(J_W)(E)$，将它在 $W$ 坐标中的矩阵 $x_W^{-1}\gamma_{\mathbb A}x_W$ 用 $g_0$ 共轭，所得矩阵为 $x_V^{-1}(a\gamma a^{-1})_{\mathbb A}x_V$，恰是 $a\gamma a^{-1}$ 在 $V$ 坐标中的有理嵌入。这给出标架移动及有理点作用的相容性。 [有理等距](#l82-spacelandherr) · [有理群元素在标架坐标中的嵌入](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l282-spaceratembed)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FLandherr%2FLandherr.lean&view=source&end=95#L91)
