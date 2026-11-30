# 振子表示的导数与实酉双对偶

写 $v_P$ 为多项式向量，$A_j,B_j$ 分别为升、降算子，$W(Y)=\sum_{a,b}Y_{ab}A_aB_b$。记 $D$ 为签名矩阵，$\omega_0$ 为实 Weil 表示。 [数学证明 · 多项式向量的无穷小位移](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean#l54-exists_hasderivat_realheisop) · [数学证明 · 升降算子与矩阵系数的关系](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean#l48-fockmatrixcoeff_raiseop_lowerop)

### L23 hasDerivAt_realWeil

设酉群曲线 $\gamma(0)=1$、$\gamma'(0)=Y$。先证 $t\mapsto\omega_0(\gamma(t))v_P$ 在 Fock 空间中可微。将 Weil 积分以 $y=\gamma(t)x$ 换元，测度保持，得到

$$
\omega_0(\gamma(t))v_P
=\Delta_0(\gamma(t))\int P(\zeta(\gamma(t)^{-1}y))
e(\gamma(t)^{-1}y)U(y)e\,d\mu(y).
$$

把 $a=\gamma(t)^{-1}$ 和 $b=a^*$ 当成独立复参数。多项式自变量可写成 $ay+P_+((y^*b)^{\mathsf T}-ay)$，Gaussian 指数写成 $-y^*bay/2$。两式对 $(a,b)$ 全纯，关于 $y$ 作实缩放时分别齐次一次与二次，在 $(I,I)$ 处恰为标准 Fock 参数。故可应用真空叠加的复微分引理。沿实曲线 $(a(t),b(t))$ 复合，再乘可微乘子，就得到所需向量导数。 [数学证明 · 真空叠加积分的复微分](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean#l35-differentiableat_superposition) · [Lean 源码 · 以逆元与其共轭转置为参数证明向量可微](/?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean&view=source&end=36#L23)

设 $B(Q,P)$ 为实际导数与 $v_{W(Y)P}$ 的差和 $v_Q$ 所取的内积，$v_Q$ 放在第一变量。真空矩阵系数为 $(\det\gamma(t)_{--})^{-1}$，其导数为 $-\operatorname{tr}Y_{--}$。$W(Y)1$ 的常数项同样为 $-\operatorname{tr}Y_{--}$，因为只有负坐标上 $A_a B_b1=-\partial_aX_b$ 可贡献常数项。因此 $B(1,1)=0$。 [数学证明 · Weil 真空系数的行列式公式](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean#l41-realweil_vacvector_zero) · [Lean 源码 · 对真空系数求导并比较多项式常数项](/?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean&view=source&end=43#L37)

再对升降算子的矩阵系数恒等式在 $t=0$ 求导。由 $\gamma(t)^*D\gamma(t)=D$ 得 $Y^*D+DY=0$。正则交换关系为 $[B_i,A_j]=\delta_{ij}$，各 $A_i$ 之间、各 $B_i$ 之间都交换，所以

$$
[W(Y),A_j]=\sum_i Y_{ij}A_i,\qquad [W(Y),B_j]=-\sum_iY_{ji}B_i.
$$

这两个公式使候选导数的矩阵系数满足同一组含 $Y_{ij}$ 和 $\bar Y_{ij}$ 的等式。具体地，第一条交换子给出 $\sum_iY_{ij}\langle v_Q,v_{A_iP}\rangle$，用 $A_i$ 的伴随 $\varepsilon_i B_i$ 将其移到第一变量。第二条乘 $\varepsilon_j$ 后，逐项用 $-\varepsilon_j\varepsilon_iY_{ji}=\bar Y_{ij}$，并用 $B_i$ 的伴随 $\varepsilon_i A_i$。减去两个候选式后，差满足

$$
B(Q,A_jP)=\varepsilon_j B(B_jQ,P),\qquad
\varepsilon_j B(Q,B_jP)=B(A_jQ,P).
$$

[引用引理 · 升降算子的正则交换关系](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean#l15-canonical_commutation) · [Lean 源码 · 对矩阵系数关系求导并用交换子抵消非齐次项](/?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean&view=source&end=53#L44)

按正负坐标代入 $A_j,B_j$ 的定义，得 $B(Q,X_jP)=B(\partial_j Q,P)$ 及 $B(X_jQ,P)=B(Q,\partial_j P)$。令 $P=1$，第二式使 $B(X_jQ,1)=0$，再用 $B(1,1)=0$ 得 $B(Q,1)=0$。第一式把第二变量中的任一单项式降到常数，故 $B(Q,P)=0$ 对所有 $P,Q$ 成立。多项式向量稠密，内积连续且正定，所以导数向量之差为零。结论是

$$
\left.\frac{d}{dt}\right|_{t=0}\omega_0(\gamma(t))v_P=v_{W(Y)P}.
$$

[数学证明 · 多项式向量稠密](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean#l70-denserange_polyvector) · [Lean 源码 · 对多项式归纳并由稠密性消去导数差](/?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean&view=source&end=59#L54)

[Lean 源码](/?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean&view=source&end=59#L23)

### L67 pairHom

设 $g$ 属于列空间的签名酉群，$h$ 属于行空间的签名酉群。矩阵空间上定义 $Y\mapsto hYg^{-1}$，向量化后为 $h\otimes(g^{-1})^{\mathsf T}$。左因子保持行型，右因子保持列型的对偶型。对角签名矩阵等于自身的逆转置，故积保持逐项乘积的签名。左右作用交换，得到双群同态。 [Lean 源码 · 构造到积签名酉群的 Kronecker 同态](/?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean&view=source&end=68#L65)

### L74 norm_pairHom_le

矩阵空间的欧氏向量范数是 Frobenius 范数。对 $Y\mapsto hYg^{-1}$，左乘、右乘的算子范数分别由 $\|h\|_{\rm op}$、$\|g^{-1}\|_{\rm op}$ 控制。又 $g^{-1}=Dg^*D$，而签名矩阵 $D$ 是欧氏酉矩阵，故 $\|g^{-1}\|_{\rm op}=\|g\|_{\rm op}$。两次作用相乘，得到 $\|\operatorname{pairHom}(g,h)\|_{\rm op}\le\|g\|_{\rm op}\|h\|_{\rm op}$。 [Lean 源码 · 通过 Kronecker 乘积的两个因子控制算子范数](/?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean&view=source&end=78#L72)

### L84 detTwist

给群同态 $f$ 和整数 $\gamma$，置 $\pi(g)=(\det g)^\gamma\omega_0(f(g))$。行列式非零，整数幂是乘法角色。它的标量作用与线性 Weil 算子交换，故 $\pi$ 仍为群表示。 [Lean 源码 · 将 Weil 表示沿 $f$ 拉回并乘行列式角色](/?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean&view=source&end=85#L82)

### L92 isUnitaryRep_detTwist

若 $f$ 连续，Weil 作用的联合连续性及行列式角色的连续性给出扭转表示的强连续性。酉元满足 $|\det g|=1$，故扭转相位在内积中抵消。原 Weil 作用保持模型内积，该内积共轭对称且正定，因而这些性质传给 $\pi$。

再设 $\|f(g)\|_{\rm op}\le a\|g\|_{\rm op}$，目标空间有 $m$ 个坐标。Weil 积分中的位移等距，所以 $\|\pi(g)\|_{L^1\to L^1}\le\|e\|_1|\Delta_0(f(g))|$。实乘子界给出 $|\Delta_0(f(g))|\le\|f(g)\|_{\rm op}^m$。合并即得 $\|\pi(g)\|_{L^1\to L^1}\le C\|g\|_{\rm op}^{m}$。 [数学证明 · 实乘子的算子范数界](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockVacuum.lean#l32-norm_realmultiplier_le) · [Lean 源码 · 验证强连续、内积不变、正性与增长](/?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean&view=source&end=97#L89)

### L99 isDerivedAction_detTwist

设指数曲线与复线性映射 $F$ 满足 $f(\exp Y)=c\,F(\exp(cY))$ 的底层矩阵等式，其中 $c=\pm1$。将 $Y$ 换成 $tY$ 并在 $0$ 求导，得到 $(f(\exp(tY)))'_{t=0}=c^2 F(Y)=F(Y)$。由 L23，Weil 因子产生 $W(F(Y))$。行列式因子在零点值为 $1$，导数为 $\gamma\operatorname{tr}Y$。乘积法则给出 $W(F(Y))+\gamma\operatorname{tr}Y\,I$，与假设的多项式 Lie 代数作用相等。 [Lean 源码 · 对指数、行列式角色与 Weil 因子应用链式法则](/?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean&view=source&end=104#L99)

### L109 realInner_detTwist_pos

设 $z$ 与 $u=f(z)$ 均正定，且 $u$ 对标签 $d_i$ 分块。非零多项式 $P$ 满足同标签异号二阶偏导为零。令 $L_u$ 为取正块和共轭负块的块对角矩阵。$u$ 的正、负主块都正定，负块逐项共轭后仍正定，故 $L_u^{-1}$ 正定。取分解 $L_u^{-1}=B B^*$。

调和矩阵系数公式将 $\langle v_P,\pi(z)v_P\rangle$ 写成

$$
\frac{(\det z)^\gamma}{\det u_{--}}
\left\langle v_{S_{B B^*}P},v_P\right\rangle ,
$$

其中 $S_M$ 是沿矩阵 $M$ 的线性变量代入。Fischer 内积给出 $S_B$ 的伴随为 $S_{B^*}$，且 $S_{B B^*}=S_B S_{B^*}$。因而内积因子等于 $\langle v_{S_{B^*}P},v_{S_{B^*}P}\rangle$。若 $S_{B^*}P=0$，再施加 $S_B$ 得 $S_{L_u^{-1}}P=0$，由代入可逆会推出 $P=0$。所以该内积严格正。两个行列式也正，得到所求的正实数。 [数学证明 · 调和多项式的矩阵系数公式](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean#l121-fockmatrixcoeff_eq_realinner) · [引用引理 · 线性变量代入的 Fischer 伴随](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean#l207-linsubst "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 用正定因子把矩阵系数化成严格正的平方](/?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean&view=source&end=119#L106)

### L127 OscillatorRep

一份振子表示数据包含三项。表示 $\pi$ 强连续、保持正定 Fock 内积且算子范数有给定次数的增长界。其沿指数曲线的导数等于多项式上的行振子作用。对满足行调和条件的非零 $P$ 与正定酉元 $z$，还要求 $\langle v_P,\pi(z)v_P\rangle>0$。 [Lean 源码 · 定义振子表示的三个性质](/?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean&view=source&end=130#L124)

### L134 OscillatorPair

在同一个 Fock 空间上取行群的振子表示与交换行列后的列群振子表示，并要求每个行算子与每个列算子交换。这些条件组成振子双对偶数据。 [Lean 源码 · 定义共用数据空间的两侧振子作用](/?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean&view=source&end=136#L132)

### L141 oscillatorPair_detTwist

在 $R\times C$ 变量的乘积签名 Fock 空间，行群用 $Y\mapsto hY$ 的 Weil 作用乘 $(\det h)^\gamma$，列群用 $Y\mapsto Yg^{-1}$ 的 Weil 作用乘 $(\det g)^{\gamma'}$。L74 及 L92 分别给出两侧的强连续、酉性和增长界。两侧矩阵作用交换，Weil 同态与标量扭转都保留此交换性。

在行Lie 代数的矩阵单位 $E_{ab}$ 上，底层作用的导数为 $E_{ab}\otimes I$。L99 给出行算子 $\sum_c A_{a,c}B_{b,c}+\gamma\delta_{ab}I$。列群的底层导数在矩阵单位 $E_{ab}$ 上为 $-I\otimes E_{ba}$，故列算子为 $-\sum_r A_{r,b}B_{r,a}+\gamma'\delta_{ab}I$。用 $B_{r,a}A_{r,b}=A_{r,b}B_{r,a}+\delta_{ab}I$，把列算子改写成

$$
-\sum_r B_{r,a}A_{r,b}+(\gamma'+|R|)\delta_{ab}I .
$$

这给出标准双对偶中列参数增加 $|R|$ 的来源。 [引用引理 · 交换行列后的多项式振子作用](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean#l111-fockdualpairswap_oscrows_e) · [Lean 源码 · 识别行与列的无穷小作用](/?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean&view=source&end=149#L138)

对正定的行群元 $h$，其在矩阵空间的作用 $h\otimes I$ 正定，并按列分块。行调和性正是每列中异号变量的二阶偏导条件，因此 L109 给出正矩阵系数。对正定列群元 $g$，$(g^{-1})^{\mathsf T}$ 正定，作用 $I\otimes(g^{-1})^{\mathsf T}$ 按行分块。交换后的调和性给出相同正性。于是两侧满足 L127 的条件，且彼此交换。 [Lean 源码 · 用两类分块的正性与调和条件构造振子双对偶](/?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean&view=source&end=149#L141)

### L151 principalMinor_kronecker_one

对 $g\otimes I$ 按列指标 $c$ 重排，得到每块为 $g$ 的块对角矩阵。取条件 $p(r,c)$ 的主子块后，第 $c$ 块只保留满足 $p(r,c)$ 的行指标 $r$。块对角行列式等于各块主子式之积，给出 $\operatorname{pm}_p(g\otimes I)=\prod_c\operatorname{pm}_{p(\cdot,c)}(g)$。 [数学证明 · 块对角主子式的乘积公式](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean#l133-principalminor_blockdiagonal) · [Lean 源码 · 重排指标再分解主子式](/?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean&view=source&end=153#L151)
