# PEL 球模型、周期映射与固定点的线性作用

### L25 ballPeriod

周期公式的首坐标是 $(e^{-1}q)^{\mathsf T}Hw_{v_0}$，接下来是 $q_1(e\overline{w_{v_0}})_2-(e\overline{w_{v_0}})_1q'$，在 $v\ne v_0$ 的分量为 $q_1w_v$。逐项运用点积双线性、$e$ 的复线性和共轭的实线性，检验对 $q$ 复线性、对 $w$ 实线性。用 mk₂' 组成所需线性映射。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FBallModel.lean&view=source&end=29#L25)

### L33 positiveBall

定义 $b$ 属于正域恰当 $x=e^{-1}(1,b)$ 满足 $\operatorname{Re}(x^{\mathsf T}H\bar x)>0$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FBallModel.lean&view=source#L33)

### L37 formReflection

定义矩阵 $J_u$，其作用为 $w\mapsto 2h(u,w)u/h(u,u)-w$，其中 $h(u,w)=\bar u^{\mathsf T}Hw$。分母非零时，它在 $u$ 上为 $+1$、在 $h(u,-)$ 的核上为 $-1$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FBallModel.lean&view=source#L37)

### L41 exists_eq_formReflection

由 IsReflection，写 $J=u r^{\mathsf T}-1$，满足 $r^{\mathsf T}u=2$，故 $u\ne0$ 且 $Ju=u$。$HJ$ 正定，给出 $h(u,u)=\bar u^{\mathsf T}HJu>0$。Hermitian 性给出 $h(u,Jw)=h(Ju,w)=h(u,w)$。将 $Jw=u(r^{\mathsf T}w)-w$ 代入并除以 $h(u,u)$，得 $r^{\mathsf T}w=2h(u,w)/h(u,u)$，故 $J=J_u$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FBallModel.lean&view=source&end=45#L41)

### L50 exists_analyticFamily_positiveBall

假设正域连通，给定标架的形式在特殊位为 $H$，且 $H$ 在 $(e\\bar y)_1=0$ 的超平面上负定。正域由一个连续函数的严格不等式定义，因此开。用其非空性，对每个参数 $b$ 选正域中的 $r(b)$，并使 $r(b)=b$ 在正域上成立。写 $b'=r(b)$、$x=e^{-1}(1,b')$、$u=\\bar x$、$a=x^{\\mathsf T}Hu>0$，令 $P_b$ 为 ballPeriod 在 $(1,b')$ 的值，$J_b$ 为 $u$ 的反射。

设 $s(w)=(e\overline{w_{v_0}})_1$、$h_b(w)=x^{\mathsf T}Hw_{v_0}$、$H_v=\Phi_v(\beta)$。构造 $B_b(P_bw,p)$ 的候选公式。在 $v_0$ 取
$$
2\pi\operatorname{Im}\Phi_{v_0}(\xi)\,
\bigl(s(w)p_1-e^{-1}(0,p')^{\mathsf T}Hw_{v_0}\bigr),
$$
在 $v\ne v_0$ 取 $2\pi\operatorname{Im}\Phi_v(\xi)\,\overline{w_v}^{\mathsf T}H_vp_v$，再求和。各项对 $w$ 实线性、对 $p$ 复线性。在 $p=P_b w$ 时，特殊位的实部除去正系数后是
$$
|s(w)|^2 a-
(w_{v_0}-\overline{s(w)}u)^*H(w_{v_0}-\overline{s(w)}u).
$$
这是展开平方得到的，因为 $e^{-1}(0,p')=\overline{w_{v_0}}-s(w)x$。余向量的共轭在 $e$ 的第一坐标为零，故若该余向量非零，题设使被减项严格负。若余向量为零而 $w_{v_0}\ne0$，则 $s(w)\ne0$。所以特殊位在 $w_{v_0}\ne0$ 时严格正。其他位在 $w_v\ne0$ 时由标架的正定性严格正。故总和在 $w\ne0$ 时严格正，推出 $P_b$ 单射。源和目标实维数相等，故得到实线性同构 $Q_b$。

在特殊位，$h_b(J_bw)=h_b(w)$，而第二坐标使用的投影 $e_2-b'e_1$ 消去 $x$。因此在该位作用 $iJ_b$、其余位作用 $i$，经 $Q_b$ 后成为乘 $i$。这给出 IsPeriodMap。用 $Q_b$ 的逆定义上式的 $B_b$。将 $p=Q_by$ 代入，特殊位除去正系数后的表达变为 $s(w)h_b(y)+s(y)h_b(w)-\overline{y_{v_0}}^{\mathsf T}Hw_{v_0}$。前两项关于 $w,y$ 对称，余项及其他位的公式由 Hermitian 性给出实部对称，且反对称差除以 $2\pi i$ 就是 polarisationForm。前面的对角正性由 isPosRiemann_of_re_pos 给出 Riemann 正性。反射的秩一公式满足 IsReflection。周期的坐标式还给出整数作用在特殊位首坐标乘 $\Phi_{v_0}(c)$、次坐标乘其共轭，在其他位乘 $\Phi_v(c)$。代入上面的 $B_b$ 公式，得到 $c$ 的伴随为 $\bar c$，并得到标配作用的等价。

在正域内 $Q_b w$ 局部等于关于 $(1,b)$ 的复线性周期公式，故全纯。若沿方向 $d$ 的周期导数在 $Q_b$ 坐标下是复线性的，取仅特殊位等于 $u$ 的 $w$。此时 $J_bu=u$，且 $s(w)=1$。沿 $d$ 的导数第二坐标对 $w$ 为 $-d$，对 $iw$ 为 $id$。复线性要求后者等于 $-id$，故 $d=0$。最后 $\beta$ 固定，且最初定义的 $B_b(Q_b w,p)$ 与 $b$ 无关。由此得到所求解析族，再由 $r(b)=b$ 得正域上的反射和周期公式。 [由对角正性推出 Riemann 正性](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean#l128-isposriemann_of_re_pos) · [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FBallModel.lean&view=source&end=94#L50)

### L99 exists_ball_chart

线性泛函 $y\mapsto a^{-1}y^{\mathsf T}Hu$ 在 $\bar u$ 处取值 $1$。以 $c\mapsto c\bar u$ 为右逆，得到直和坐标，再将核按维数同一为 BallBase，得到 $e$ 及两个坐标恒等式。若 $x=e^{-1}(1,b)$，则 $(x-\bar u)^{\mathsf T}Hu=0$。对 $0\le t\le1$，$e^{-1}(1,tb)=\bar u+t(x-\bar u)$，Hermitian 性使交叉项消失。其 Hermitian 值为 $(1-t^2)a+t^2x^{\mathsf T}H\bar x$，当 $b$ 在正域时严格正。故正域关于 $0$ 星形凸。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FBallModel.lean&view=source&end=108#L99)

### L112 exists_roots_eq_erase

由 $Y(1,0)=(\nu,0)$ 和 $Y(0,w)$ 的首坐标总为零，$Y=\nu\oplus N$，其中 $N$ 是第二分量上的限制在标准基中的矩阵。由 charpoly_prodMap，$\chi_Y=(X-\nu)\chi_N$。两因子非零，由 roots_mul，多重集 $\chi_Y$ 的根比 $\chi_N$ 恰好多一个 $\nu$，作 erase 即得。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FBallModel.lean&view=source&end=116#L112)

### L120 AnalyticFamily.ballPoint

用族的固定标架和 $b=p_1$ 处的反射，令第 $i$ 个标记向量为 $Q_b^{-1}((p_2)_i)+P_i$。$(f.\mathrm{torus}\,b)$ 的 isSignedFrameFor 为此点提供所需标架证明。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FBallModel.lean&view=source&end=122#L120)

### L126 AnalyticFamily.heckeTranslate

从 $\gamma\in\mathrm{GU}^+$ 取正的有理相似因子 $c$ 及其整有限阿代尔单位条件。将标架改成 $g\gamma$，并将 $\beta$ 和 $B$ 都乘 $c$。isFrameFor.mul_iff 给出新标架性质，Riemann 形式及 polarisationForm 都同样缩放。$c>0$ 保证对角正性和 Riemann 正性。反射、周期和解析域沿用原族，故周期的解析性和导数条件原样成立。标量乘法与伴随恒等式相容，且同一标准作用等价仍适用。原来的形式常值性质乘 $c$ 后给出新族的常值性质。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FBallModel.lean&view=source&end=134#L126)

### L139 exists_ball_family

从 $o$ 取出标架形式 $\beta$，写 $H=\Phi_{v_0}(\beta)$。L41 给出其反射是某条 $H$ 正直线 $\mathbb C u_0$ 上的反射。用 L99 选 $e$，于是 $e(\bar u_0)=(1,0)$。在 $(e\bar y)_1=0$ 的超平面上，原反射作用为 $-1$。$HJ_0$ 正定因此推出 $H$ 在该超平面严格负。正域含 $0$，由星形凸而连通。L50 给出族 $f$，周期公式和选取的坐标使 $f.\mathrm{ballPoint}(o.P,0)=o$。对于任一同标架的点，conj_eq_smul 在相似因子 $1$ 处表明它的 $\beta$ 相同。L41 仍将其反射写成某条 $H$ 正直线的反射。该直线的共轭向量首坐标非零，否则落入负定超平面。将首坐标归一化为 $1$ 得 $b$ 在正域，标记向量经 $Q_b$ 便给出所需参数。

现取题设在原点的级别同构 $z$，设 $Z_v=\Phi_v(z)$，$\mu$ 为指定特征根。由级别条件和 GU 相似性，similitude_and_root_norm 给出 $z^*\beta z=c\beta$，且各 CM 分量的每个特征根 $r$ 满足 $r\bar r=c$。由原点反射是指定的特征反射及特征多项式可分，$Z_{v_0}u_0=\mu u_0$。Hermitian 相似关系使 $\bar Z_{v_0}$ 在 $e$ 坐标中保留首坐标直线和其坐标补空间。L112 将它写成 $\bar\mu\oplus N$，其中 $N$ 的特征根是 $Z_{v_0}$ 的其他根的共轭。取球坐标的作用为 $\bar\mu^{-1}N$，标记的作用为 $G(\alpha_i)$，其中
$$
G(a)=(\Phi_{v_0}(a)\mu)\oplus(\overline{\Phi_{v_0}(a)}N)
\oplus\bigoplus_{v\ne v_0}\Phi_v(a)Z_v.
$$
它们组成所求 $K$。因正域开且含 $0$，邻近 $0$ 时 $b$ 与 $b'=(Kq)_1$ 都在正域。把 $Z_{v_0}^*HZ_{v_0}=cH$ 和 $c=\mu\bar\mu$ 代入周期公式，逐分量得 $Q_{b'}(azw)=G(a)Q_b(w)$，这里 $azw$ 表示各分量的有理作用。取 $a=1$，由 IsPeriodMap.ratConj_eq 得到反射的共轭关系。取 $a=\alpha_i$ 得标记的齐次部分经过 $K$ 转换，剩下的差是原点的标架格条件。级别条件也沿用原点的条件，于是同一个 $z$ 给出邻域内的级别同构。

展开 localTerm，Lagrange 因子除以它在零点的值，逐根化为 $1-t\bar r/\bar\mu$，因为 $\mu t-r=-r(1-t\bar r/\bar\mu)$。这是球坐标块的行列式。对每个标记，IsLieRoot 在特殊位选 $\mu$，在共轭特殊位选除 $\bar\mu$ 外的根，在其他位选 CM 型相应的根。因此含 $t$ 的因子相乘为 $\det(1-tG(\alpha_i))$，其余因子取各自在 $t=0$ 的值。用 det_prodMap 和 det_one_sub_smul_eq_prod_roots 合并所有块，得到所求 localTerm 等式。 [级别同构的相似因子与特征根模长](/proof/notes?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean#l275-issignedframeforsimilitude_and_root_norm) · [从周期映射等式得到反射共轭](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FRiemannFormAdelic.lean#l37-isperiodmapratconj_eq) · [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FBallModel.lean&view=source&end=199#L139)
