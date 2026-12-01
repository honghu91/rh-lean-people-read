# Theta 级数、Frobenius 维数公式与扭平移

### L28 exists_factor_of_automorphy

设函数处处非零。写 $g_l(z)=f(l+z)/f(z)$，并取常数对数导数条件 $Dg_l(z)=g_l(z)a_l$ 中的复线性泛函 $a_l$。恒等式 $g_{l+m}(z)=g_m(z)g_l(m+z)$ 在零点求导。用平移的链式法则和乘积法则，并除以非零的 $g_{l+m}(0)$，得到 $a_{l+m}=a_l+a_m$。满秩格的整数基同时给出 $V$ 的实基，将 $l\mapsto a_l$ 沿这组基实线性延拓，记相应双线性形式为 $B$。函数 $g_l(z)\exp(-B(l,z))$ 的全导数恒为零，由 is_const_of_fderiv_eq_zero 等于其在 $0$ 的值 $f(l)/f(0)$，给出自动因子公式。对 $l,m\in L$，交换顺序用公式计算 $f(l+m)$，约掉 $f(l)f(m)/f(0)$，得 $\exp B(l,m)=\exp B(m,l)$，故实部相等。用 $L$ 实张成 $V$ 及双线性，将该对称式推广到任意两向量。 [Lean 源码](/?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean&view=source&end=40#L28)

### L42 类型类实例 L42

商映射连续，且沿格 $L$ 平移保持不变。由 isCompact_range_of_periodic，其像紧。range_mk 给出该像是整个商，故商空间紧。 [Lean 源码](/?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean&view=source&end=43#L42)

### L46 IsPosRiemann.nondegenerate

记 Riemann 形式为 $E$。对每个非零 $u$，取第二个自变量为 $iu$，则 $E(u,iu)>0$。这给出左分离性，由 Nondegenerate.ofSeparatingLeft 得到非退化。 [Lean 源码](/?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean&view=source&end=47#L46)

### L52 IsPosRiemann.eventually_add_neg

在单位球面上，$u\mapsto E_B(u,iu)$ 严格正，且 $(A,u)\mapsto E_{B-A}(u,iu)$ 联合连续。紧球面的 eventually_forall_mem 使正性在 $A=0$ 的同一个邻域内对所有单位向量成立。再对非零 $u$ 代入 $u/\|u\|$，用双线性乘回正因子 $\|u\|^2$ 即可。 [Lean 源码](/?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean&view=source&end=55#L52)

### L57 IsAppellHumbert.isFullRankLattice_dualLattice

把 $L$ 写成其整数基的整数张成，并把同一组向量视为 $V$ 的实基。将 L46 的非退化性代入 dualSubmodule_span_of_basis，对偶格就是相应对偶实基的整数张成，故为满秩格。 [Lean 源码](/?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean&view=source&end=59#L57)

### L61 IsPosRiemann.isDualFamily

对 $a\in L^\vee$，函数 $x\mapsto\mathbf e(E(x,a))$ 连续，且因 $E(L,a)\subseteq\mathbb Z$ 沿 $L$ 平移不变。双线性和 $\mathbf e(t+t')=\mathbf e(t)\mathbf e(t')$ 给出两个变量的特征律。各值都在单位圆上，取负对应取逆。若在每个 $a\in L^\vee$ 上特征值都为 $1$，则 $E(x,a)\in\mathbb Z$。用反对称性和格基的双重对偶公式 dualSubmodule_flip_dualSubmodule_of_basis，得到 $x\in L$。若某个 $a$ 对全体 $x\in V$ 给出平凡特征，则实线性泛函 $E(-,a)$ 的像落在 $\mathbb Z$，用 eq_zero_of_exp_eq_one 得该泛函为零，再由非退化性得 $a=0$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean&view=source&end=68#L61)

### L75 IsAppellHumbert.isCompact_range_norm_thetaShift

函数 $a\mapsto\|\exp(-B(a,a)/2)f(a)\|$ 连续。沿格平移时，thetaShift_add_mem 只引入一个模为 $1$ 的因子，所以范数沿 $L$ 周期。应用 isCompact_range_of_periodic。 [Lean 源码](/?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean&view=source&end=77#L75)

### L81 IsAppellHumbert.apply_smul_of_nonpos

令 $G(t)=\exp(-t^2 B(u,u)/2)f(tu)$。$G$ 是整函数。将 $t=a+ib$ 代入，用 $B$ 的实双线性、第二变量的复线性及实部对称性，得到
$$
\operatorname{Re}\bigl((B(tu,tu)-t^2B(u,u))/2\bigr)=\pi b^2 E(u,iu)\le 0.
$$
故 $\|G(t)\|\le\|\exp(-B(tu,tu)/2)f(tu)\|$，右边由 L75 一致有界。liouville_theorem_aux 给出 $G(t)=G(0)=f(0)$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean&view=source&end=87#L81)

### L91 IsAppellHumbert.eq_exp_of_ne_zero

固定 $z$。若 $E(z,iz)\le0$，对 $f$ 用 L81。否则对全纯且处处有定义的 $1/f$ 用 L81，其自动因子为 $(-B,\chi^{-1})$，相应 Riemann 值取反。取倒数后两支都给出 $f(tz)=\exp(t^2B(z,z)/2)f(0)$。在 $t=i$ 处与将 $iz$ 代入 $t=1$ 的结果比较模长，由 $f(0)\ne0$ 及实指数单射得 $\operatorname{Im} B(iz,z)=\operatorname{Re}B(z,z)$，即 $E(z,iz)=0$。由 $B$ 的实部对称性及第二变量的复线性，$E(iu,iv)=E(u,v)$。于是双线性与反对称性使 $E(u+iv,i(u+iv))=-2E(u,v)$，故 $E=0$。最后在 $z=0$ 写出 $f$ 沿 $l\in L$ 的变换律，并与刚得到的 $f(l)$ 比较，约去指数和 $f(0)$，得 $\chi(l)=1$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean&view=source&end=98#L91)

### L105 IsAppellHumbert.summable_and_analyticAt_tsum

假设对每个向量，$T_c x$ 在 $b$ 附近关于参数解析，且对非零 $x$ 有 $\operatorname{Re}B(x,T_b x)>0$。记 $q=(c,\xi,u,z)$，并写指数 $X(q,l)=\xi(u+T_c l)-B(l,z)-B(l,T_c l)/2$。$T_c$ 在 $b$ 连续，这是逐点解析性经 continuousAt_clm_apply 在有限维空间上的结论。在 $\mathbb R\times V$ 的单位球面上考虑下式。
$$
\operatorname{Re}X((c,(s\delta)(\xi,u,z)),x)+s\delta\|x\|<s^2.
$$
当 $\delta=0$、$c=b$ 时，左边是 $-\operatorname{Re}B(x,T_bx)/2$。若 $x\ne0$ 它严格负，若 $x=0$ 则 $s^2>0$。由连续性和球面紧性，可固定 $\delta>0$，使不等式在 $(b,\xi,u,z)$ 的一个邻域内对整张球面成立。将 $(\delta^{-1},l)$ 归一化。指数对格变量和后三个参数同时缩放为二次齐次，范数项也如此，故乘回范数平方得到 $\operatorname{Re}X(q,l)+\|l\|\le\delta^{-2}$。由于 $|\chi(l)|=1$，各项由 $\exp(\delta^{-2})\exp(-\|l\|)$ 支配。离散格的范数沿余有限滤子趋于无穷，指数衰减快于格上可和的 $\|l\|^{-\operatorname{rank}L-1}$，故支配序列可和。这也给出基点处的收敛。在该邻域内结合 $T_c$ 的逐点解析性，每一项复可微。将和写成计数测度的积分，应用 eventually_differentiableAt_integral 和 analyticAt_of_eventually_differentiable，得到总和的解析性。 [Lean 源码](/?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean&view=source&end=123#L105)

### L128 IsAppellHumbert.poincareSeries_spec

在 L105 中取 $T=1$ 及参数 $(\xi,u,z)=(B(x,-),y-x,y)$，得到逐点可和性、两变量联合连续性及第二变量全纯性。对 $m\in L$，展开第 $l$ 项在 $z+m$ 的值，用 $\chi$ 的半特征律及 $B(m,l)-B(l,m)=2\pi iE(m,l)$，它等于在 $z$ 的第 $m+l$ 项乘 $\chi(m)\exp(B(m,z)+B(m,m)/2)$。以格的加法双射重排，得到 theta 变换律。对角处的第 $l$ 项为 $\mathbf e(E(x,l))\exp(-B(l,l)/2)/\chi(l)$。由 isPosRiemann_of_re_pos 得正 Riemann 形式，再用 L61 的对偶特征族与 tsum_coeff_eq_quotMean，平均值只取 $l=0$ 的系数 $\chi(0)^{-1}$。该系数非零，故存在对角点的值非零。 [对偶特征展开的常数项与商平均](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean#l50-isdualfamilytsum_coeff_eq_quotmean) · [Lean 源码](/?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean&view=source&end=139#L128)

### L148 IsAppellHumbert.finrank_sq_eq_relIndex

设 $\mathcal H$ 是所给 theta 空间，$Q=L^\vee/L$，$\tau_a$ 是扭平移。令
$$
T(u,v)=\tfrac i2(B(iu,v)+iB(u,v)).
$$
由 $B$ 的实部对称性和第二变量的复线性，$T$ 对称且复双线性。$B+T$ 和 $B$ 给出同一 Riemann 形式及同一 $\chi$，并且 $\operatorname{Re}(B+T)(u,u)=\pi E(u,iu)>0$（$u\ne0$）。L128 给出 $K_{B+T}(w,w)\ne0$。由 of_riemannForm_eq，乘以 $\exp(-T(z,z)/2)$ 把 $K_{B+T}(w,z)$ 转到 $\mathcal H$，所得 $f$ 仍满足 $f(w)\ne0$。 [在 Riemann 形式相同时转换 theta 函数](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean#l183-isappellhumbertof_riemannform_eq)

对任意线性无关的 $s_1,\ldots,s_r\in\mathcal H$ 和 $r$ 元组 $t$，定义
$$
P(s,t;b,x)=\exp(T(b,b)/2)\sum_i\overline{(\tau_x s_i)(0)}(\tau_x t_i)(b),\qquad
m(s,t;b)=\int_{V/L}P(s,t;b,x)\,dx,
$$
其中积分取归一化的商测度。扭平移在 $(x,b)$ 连续。沿 $L$ 平移 $x$ 时，两个 theta 因子各得同一个单位模因子，一个取共轭，故乘积周期。积分函数在商上联合连续，并对 $b$ 逐点全纯，故由 isAnalyticFamily_of_differentiable 和 analyticAt_integral，$m$ 对 $b$ 全纯。将积分变量平移 $b$，展开扭平移，并用 $\operatorname{Re}B(u,v)=\operatorname{Re}B(v,u)$，得到 $P(t,s;-b,x+b)=\overline{P(s,t;b,x)}$，从而 $m(t,s;-b)=\overline{m(s,t;b)}$。于是 $\exp(-m(s,t;-b)m(t,s;b))$ 是模长至多 $1$ 的整函数。若 $m(s,t;0)=0$，由 Liouville 定理它恒等于 $1$。取模得 $m(t,s;b)=0$ 对所有 $b$ 成立。

对每个 $q\in Q$ 固定代表 $\dot q$。映射 $\Psi(t)(q)=m(\tau_{\dot q}s,t;0)$ 对 $t$ 线性。证明它单射时，设 $\Psi(t)=0$。给定 $a\in L^\vee$，其代表写作 $a+l$，$l\in L$，由上一段知 $m(t,\tau_{a+l}s;b-a)=0$。将 $\tau_{a+l}$ 改成 $\tau_a$ 时，只差一个非零的格平移标量。再用 thetaShift_comm 将 $\tau_a$ 移过 $\tau_x$，在 $b-a$ 求值回到 $b$。此时积分函数是 $\mathbf e(E(x,a))P(t,s;b,x)$ 乘与 $x$ 无关的非零因子。故对所有 $a$，$P(t,s;b,-)$ 的对应 Fourier 系数为零。由 L61 的对偶族及 eq_zero_of_coeff，它恒为零。在 $b=X-y$ 和 $x=y$ 求值，约掉指数因子，得到 $\sum_i\overline{t_i(y)}s_i(X)=0$ 对所有 $X$ 成立。$s_i$ 线性无关，故 $t_i(y)=0$ 对一切 $i,y$ 成立。 [扭平移的交换公式](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FLieExponential.lean#l170-isappellhumbertthetashift_comm) · [全部 Fourier 系数为零推出函数为零](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FFundamentalDomain.lean#l85-isdualfamilyeq_zero_of_coeff)

$L$ 与 $L^\vee$ 满秩，故 $Q$ 有限。先以单个 $f$ 作线性无关族，单射把 $\mathcal H$ 嵌入 $\mathbb C^Q$，得 $\mathcal H$ 有限维。设其维数为 $d$，再以基作 $s$，同一单射给出 $d^2\le |Q|$。

反向不等式来自 $\{\tau_{\dot q}:q\in Q\}$ 的线性无关性。它们是所有共轭作用 $M\mapsto\tau_{-y}M\tau_y$ 的共同特征向量，特征值为 $\mathbf e(E(\dot q,y))$。这由扭平移的乘法和交换公式给出。若两个特征值函数相同，代表之差对所有 $y\in L^\vee$ 的特征值为 $1$，由 L61 落入 $L$，所以两类相同。每个向量都非零，因为 $\tau_{\dot q}f$ 在 $w-\dot q$ 的值是 $f(w)$ 的非零倍。对不同的特征值函数，共同特征空间由 eigenspaces_iSupIndep 及 iSupIndep.iInf 构成直和族。因此 $|Q|\le\dim\operatorname{End}_{\mathbb C}(\mathcal H)=d^2$。两边相等，代表的扭平移已经张成全体自同态。$|Q|$ 是所求格指数，且 $f\ne0$ 保证 $d>0$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean&view=source&end=197#L148)

### L204 IsAppellHumbert.thetaSpace_le_of_thetaShift_mem

由 Projective.exists_dual_eq_one 取线性泛函 $\ell$，满足 $\ell(f)=1$。给定 $g\in\mathcal H$，秩一自同态 $u\mapsto\ell(u)g$ 将 $f$ 送到 $g$。在 $f$ 处求值落入 $S$ 的自同态构成子空间。题设让所有对偶格扭平移落入其中，L148 说它们张成全部自同态，故其中包含上述秩一映射，得到 $g\in S$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean&view=source&end=207#L204)

### L212 IsAppellHumbert.schur_lemma

由 Commute.span_left，与各扭平移交换蕴含与其线性张成交换。L148 将这个张成等同于整个自同态代数，故 $Q$ 在其中心。Algebra.IsCentral.mem_center_iff 将中心元素写成 $c\cdot1$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean&view=source&end=214#L212)

### L216 IsAppellHumbert.exists_theta_ne_zero

若 theta 空间为零子空间，其维数为零，与 L148 的维数严格正矛盾。由 exists_mem_ne_zero_of_ne_bot 取得非零元。 [Lean 源码](/?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean&view=source&end=217#L216)

### L219 IsAppellHumbert.exists_nsmul_mem_of_mem_dualLattice

取 $N=[L^\vee:L]$。L148 给出它是正维数的平方，故 $N\ne0$。由 nsmul_relIndex_mem，每个 $a\in L^\vee$ 乘 $N$ 后落入 $L$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean&view=source&end=220#L219)
