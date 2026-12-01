# 紧群 Weyl 特征标与离散系列的 K 型重数

记 $K=U(\operatorname{diag}\varepsilon)\cap U(N)$，$m_\nu$ 为权主子式乘积，$c_\nu=\int_K|m_\nu|^2$。紧群测度归一为概率。

### L21 HCParam.kTypeChar

定义 $\chi_\nu(g)=c_\nu^{-1}\int_K m_\nu(y^{-1}gy)\,dy$。被积函数联合连续，且积分参数在紧集内，所以积分随 $g$ 连续。换元 $y$ 的 Haar 左移可看出 $\chi_\nu$ 在共轭下保持。 [Lean 源码 · 取共轭平均并验证连续性](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean&view=source&end=24#L19)

### L30 Orbital.exists_maxCompactU_of_blocks

给每个符号纤维上的标准酉矩阵，先按符号纤维的不交并拼成块对角矩阵，再重排回原指标。该矩阵保标准内积，也与符号矩阵交换，因此保符号形式，给 $K$ 中的元素。取其各符号块即返回给定的矩阵。 [Lean 源码 · 拼接各酉块并重排指标](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean&view=source&end=36#L30)

### L43 Orbital.weyl_character_kTypeChar

设 $l$ 单射且 $\nu$ 对 $-l$ 为 $K$ 优势权。在每个符号块中按 $l$ 排序，倒序后 $\nu$ 成为非增整数列。用相邻差构造 Young 图形权，再对该块的所有坐标加同一行列式扭转，恢复 $\nu$。取各块 Weyl 模的张量积表示 $R$。最高系数公式给出向量 $v$ 与线性泛函 $w$，满足 $wR(k)v=m_\nu(k)$，且 $w(v)=m_\nu(1)=1$。 [Lean 源码 · 从有序整数权构造图形与扭转](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean&view=source&end=63#L38)

令 $B=\int_K R(y)(vw)R(y)^{-1}\,dy$，其中 $vw$ 是秩一算子。由 Haar 不变性，$B$ 与 $R(K)$ 交换。各酉块可任意选取，故 Schur 引理给 $B=zI$。另一方面

$$
w Bv=\int_K m_\nu(y)m_\nu(y^{-1})\,dy
=c_\nu ,
$$

所以 $z=c_\nu$。再取 $\operatorname{tr}(R(g)B)$，用迹的循环性将它写成 $\int_K m_\nu(y^{-1}gy)\,dy$。因此平均定义的 $\chi_\nu$ 恰为 $\operatorname{tr}R$。 [共轭平均给交换算子](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurOrthogonality.lean#l63-exists_intertwining_mean) · [紧块上的 Schur 引理](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean#l40-scalar_of_commute_schur) · [Lean 源码 · 用同一个平均求迹与归一化常数](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean&view=source&end=76#L64)

在对角环面上，表示迹是所有表格权单项式之和，因此为 Laurent 多项式。对每个符号块用 Weyl 特征标公式。分母为按 $l$ 升序的 Vandermonde 乘积，分子的指数为 $\nu+\delta$，其中 $\delta_i$ 是本块中排在 $i$ 前面的指标数。对各块相乘，再把各块行列式合成全指标上的交错式，得到

$$
\left(\prod_{\varepsilon_a=\varepsilon_b,\ l_b<l_a}(x_a-x_b)\right)\chi_\nu(x)
=\sum_{w\in W_K}\operatorname{sgn}(w)x^{(\nu+\delta)\circ w}.
$$

公式使用乘积形式，因此同样适用于对角坐标重合的点。 [交错式的行列式表达](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean#l72-orbitaltoruseval_alternant) · [Lean 源码 · 将块上的 Vandermonde 和分子行列式相乘](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean&view=source&end=85#L73)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean&view=source&end=85#L43)

### L90 Orbital.weyl_denominator

取零权 $\nu=0$，此时 $m_0=1$，$c_0=1$，所以 $\chi_0=1$。上条给根乘积和权 $\delta$ 的交错式在环面上取值相同。由环面取值确定 Laurent 多项式，两者相等。 [环面取值的单射性](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean#l77-orbitaleq_of_toruseval_eq) · [Lean 源码 · 在特征标公式中取零权](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean&view=source&end=92#L87)

### L94 Orbital.exists_conj_diagTorusK

给定 $k\in K$，可取符号块内的酉对数 $X$ 使 $k=\exp X$。在每个符号块上，$-\mathrm iX$ 为 Hermitian。由谱定理，取标准酉特征基将它对角化。将这些特征基拼成 $y\in K$，再取指数，得到 $k=y\operatorname{diag}(x)y^{-1}$，其中 $x_i$ 为实特征值各自的单位模指数。 [Lean 源码 · 对每个块的 Hermitian 对数使用谱定理](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean&view=source&end=103#L94)

### L111 Orbital.integral_mul_conj_kTypeChar

展开 $\overline{\chi_\nu(k)}$ 为权主子式的共轭平均。在紧群积上可用 Fubini。固定平均变量 $y$，在 $k$ 积分用 $k\mapsto y k y^{-1}$，保持 Haar 测度。于是得到

$$
\int_K f(k)\overline{\chi_\nu(k)}\,dk
=\frac1{c_\nu}\iint_{K^2}\overline{m_\nu(k)}\,f(yky^{-1})\,dk\,dy .
$$

[Lean 源码 · 展开平均后对每个 $y$ 作共轭换元](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean&view=source&end=116#L111)

### L118 Orbital.integral_conj_kTypeChar

若 $\nu=0$，被积函数为 $1$。若 $\nu\ne0$，通过上条只需证 $\int_K m_\nu(k)\,dk=0$。对角环面左移将 $m_\nu(k)$ 乘上字符 $x^\nu$，而 Haar 积分保持。若积分非零，$x^\nu$ 对所有 $x$ 都为 $1$，由 Laurent 单项式的线性无关性推出 $\nu=0$，矛盾。因此非零权的平均消失。 [Lean 源码 · 用环面左移排除非零权](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean&view=source&end=123#L118)

### L128 Orbital.exists_kType_multiplicity

设 $l$ 在正秩下满足大间隔条件，$\nu$ 对 $-l$ 为 $K$ 优势权。记 $\psi=\psi_\lambda$、$\Lambda$ 为最低 $K$ 型权，$\iota$ 为以形式维数归一化的 $L^2$ 嵌入。固定 $x\in G$，定义 $L^2$ 上的连续线性泛函

$$
\phi_x(w)=\int_K \overline{m_\nu(k)}
\langle\iota\psi,R(xk)w\rangle\,dk .
$$

由再生公式，$\phi_x(\iota y)=\int_K\overline{m_\nu(k)}y(xk)\,dk$。在生成模的每个有限维滤过片 $W_t$ 内，取 Riesz 代表 $z_t$，使 $\langle z_t,y\rangle=\phi_x(\iota y)$。有限维性来自生成元的最高向量条件与 Casimir 下界。 [再生公式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FSchurOrthogonality.lean#l133-hcparamhaslargegaptol2_spec) · [Lean 源码 · 构造滤过片中的 Riesz 代表](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean&view=source&end=147#L125)

对右平移 $R(j)$，$j\in K$，将 $k$ 积分中的右移吸收，得到

$$
\phi_x(R(j)\iota y)=\int_K m_\nu(j k^{-1})\,y(xk)\,dk .
$$

右边随 $j$ 在单位元附近解析。左三角变换律给导数的对角权 $\nu$，并使相反三角方向的导数为零。把这些导数通过 $\iota$ 的导出作用送回 $W_t$，再用同号矩阵单位互为伴随，可知 $z_t$ 本身满足权 $\nu$ 的最高向量条件。 [三角权的方向导数](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean#l21-fderiv_eq_of_borel_equivariant) · [Lean 源码 · 由泛函的变换律得到代表元的最高权](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean&view=source&end=162#L148)

取 $s$ 至少是权 $\nu$ 与最低权的紧 Casimir 值之差。$z_{\max(s,t)}-z_s$ 与 $W_s$ 正交，且仍在权 $\nu$ 的紧 Casimir 特征空间中。由滤过的 Casimir 正交性，该差与所有滤过片正交。故同一个 $z_s$ 在整个生成模上代表 $\phi_x$。取 $W_s$ 中权为 $\nu$ 的最高向量组成的子空间 $V$ 的标准正交基 $(b_i)$。最高权投影公式给 $\langle z_s,b_i\rangle=c_\nu b_i(x)$，于是 $z_s=\sum_i c_\nu\overline{b_i(x)}b_i$。 [Casimir 滤过的正交性](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirGrowth.lean#l94-mem_orthogonal_filtration_of_casimirk) · [最高向量的紧群权投影](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FKernelFixes.lean#l44-hcparamiskhighestintegral_conj_weightminors_smul) · [Lean 源码 · 用滤过正交合并所有 Riesz 代表](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean&view=source&end=172#L163)

两个泛函 $\phi_x$ 与 $\langle\iota z_s,\cdot\rangle$ 在生成模上相同。对二者之差使用系数映射的唯一性，等式也适用于 $R(x^{-1})\iota\psi$。由右平移酉性与再生公式，此时两边分别给 $\int_K\overline{m_\nu(k)}\psi(xkx^{-1})\,dk$ 和 $\overline{z_s(x)}$。所以

$$
\frac1{c_\nu}\int_K\overline{m_\nu(k)}\psi(xkx^{-1})\,dk
=\sum_i|b_i(x)|^2 .
$$

[系数映射的唯一性](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FAnalyticVectors.lean#l17-hcparamiskhighestcoeffmap_eq_zero) · [Lean 源码 · 将有限维正交基公式应用于移动的生成元](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean&view=source&end=172#L163)

展开 $\chi_\nu$ 的共轭平均后，题设对 $g$ 的被积函数就是右式在 $x=g^{-1}y,\ y\in K$ 的平均。各 $b_i$ 都平方可积，且 Haar 换元保持积分，所以该函数可积。乘形式维数并积分，得到 $\sum_i\|\iota b_i\|_2^2=\dim V$，是非负整数。若 $\nu=\Lambda$，最低 $K$ 型投影把上式左边变成 $|\psi(x)|^2$，归一化积分为 $1$。若 $\nu-\Lambda$ 在根锥外，投影为零，重数也为零。 [最低权投影及根锥外的消失](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FKTypeProjection.lean#l21-integral_conj_weightminors_mul_dscoeff) · [Lean 源码 · Haar 积分给维数，投影给最低重数与根锥条件](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean&view=source&end=183#L173)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FKTypeMultiplicity.lean&view=source&end=183#L128)
