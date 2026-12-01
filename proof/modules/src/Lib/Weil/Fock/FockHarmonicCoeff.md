# Fock 内积与振子表示的调和矩阵系数

记 $v_P(x)=P(\zeta(x))e(x)$，$U(x)$ 为 Heisenberg 位移，$C_u(Q,P)=\langle v_Q,\omega_0(u)v_P\rangle$。内积在第一变量共轭线性。设 $A_j=\operatorname{raiseOp}_j$、$B_j=\operatorname{lowerOp}_j$。在正坐标二者分别为 $X_j,\partial_j$，在负坐标分别为 $-\partial_j,X_j$。 [数学证明 · 多项式向量上的无穷小位移](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean#l54-exists_hasderivat_realheisop) · [升降算子的定义](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean#l45-raiseop "从这组定义或引理的第一条中文小节开始")

### L19 exists_enorm_le_mul_weightedNorm_of_sub

固定自然数 $N$、实数 $t\ge0$ 及连续线性泛函 $\ell$。若 $t<1$，假设对每个向量 $v$ 及每个实数 $B$，只要 $|\ell(v)-\ell(U(y)v)|\le B$ 对所有 $\|y\|_\infty\le t$ 成立，就有 $|\ell(v)|\le B$。记 $M_N$ 为第 $N$ 阶加权矩。要证明 $|\ell(v)|\le C_N\|\ell\|t^N M_N(v)$，由真空重建引理，只需将

$$
F(z)=\frac{|\ell(U(z)e)|}{(1+\|z\|_\infty)^N}
$$

控制为 $C_N\|\ell\|t^N$。$F$ 已有上界 $\|\ell\|\|e\|_1$。 [数学证明 · 由真空位移上的界控制泛函](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean#l44-norm_le_weightednorm) · [Lean 源码 · 归结到真空位移的归一化系数](/?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean&view=source&end=29#L17)

定义 $a(y,w)=e-\beta(w,\mathbf1)^2U(y)e$。在 $(y,w)\to(0,0)$ 时，它的 $L^1$ 范数趋于零。而由位移矩的增长界，$M_{2N}(a(y,w))$ 在零点附近有界。Cauchy–Schwarz 给出 $M_N(a)^2\le M_0(a)M_{2N}(a)$。于是可以选整数 $n>0$，使得 $\|y\|_\infty,\|w\|_\infty\le 1/n$ 时有 $M_N(a(y,w))\le1/2$。

若 $t<1/[n(1+\|z\|_\infty)]$，则每个 $\|y\|_\infty\le t$ 都满足上述条件，其中取 $w=y\cdot\bar z$ 为逐坐标乘积。这个 $w$ 使 $\beta(w,\mathbf1)=\beta(y,z)$。由 Heisenberg 交换公式，

$$
U(z)e-U(y)U(z)e=U(z)a(y,y\cdot\bar z).
$$

若 $M\ge0$ 为 $F$ 的上界，重建界给出 $|\ell(U(z)a)|\le M M_N(U(z)a)\le (M/2)(1+\|z\|_\infty)^N$。小位移条件用于 $v=U(z)e$，得 $F(z)\le M/2$。 [引用引理 · 非负积分的 Cauchy–Schwarz](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean#l46-sq_lintegral_le) · [Lean 源码 · 让相位与平移的总误差在矩范数中缩小](/?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean&view=source&end=39#L22)

若 $t\ge1/[n(1+\|z\|_\infty)]$，则由已有的算子范数界直接得 $F(z)\le\|e\|_1 n^N\|\ell\|t^N$。因此任意上界 $M$ 都可缩小到 $\max(M/2,\|e\|_1 n^N\|\ell\|t^N)$。取上确界即得所需界，可取 $C_N=\|e\|_1 n^N$。 [数学证明 · 从二分缩小推出统一上界](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FCircleMean.lean#l169-le_of_halving) · [Lean 源码 · 合并大、小两种位移尺度后调用二分界](/?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean&view=source&end=29#L26)

[Lean 源码](/?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean&view=source&end=39#L19)

### L41 realWeil_vacVector_zero

一般 Weil 真空归一化给出 $\overline{\Delta_0(u)}(\omega_0(u)e)(0)=1$。而 $\overline{\Delta_0(u)}=\det u_{--}$，故 $(\omega_0(u)e)(0)=(\det u_{--})^{-1}$。 [数学证明 · Weil 乘子的真空矩阵系数](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FWeilOperators.lean#l81-heisenbergisvacuumconj_delta_mul_weilrep_vacelem) · [Lean 源码 · 将实乘子识别为负块行列式的共轭](/?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean&view=source&end=42#L41)

### L46 fockMatrixCoeff

给定 $u$、$Q$、$P$，取 Weil 作用后的 Fock 内积 $C_u(Q,P)=\langle v_Q,\omega_0(u)v_P\rangle$。它对 $Q$ 共轭线性，对 $P$ 线性。 [Lean 源码 · 定义多项式向量之间的矩阵系数](/?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean&view=source&end=46#L44)

### L48 fockMatrixCoeff_raiseOp_lowerOp

沿 $v=c e_j$ 作实参数位移。由 Weil 协变性与 Heisenberg 内积不变性，

$$
\left\langle v_Q,\omega_0(u)U(tv)v_P\right\rangle
=\left\langle U(-tuv)v_Q,\omega_0(u)v_P\right\rangle .
$$

两边在 $0$ 求导，用无穷小位移 $D(v)=\sum_i(v_i A_i-\overline{v_i}\varepsilon_i B_i)$。右边第一变量共轭线性，因此得到

$$
\begin{aligned}
c\,C_u(Q,A_jP)-\bar c\,\varepsilon_j C_u(Q,B_jP)
={}&c\sum_i u_{ij}\varepsilon_i C_u(B_iQ,P)\\
&-\bar c\sum_i\overline{u_{ij}}C_u(A_iQ,P).
\end{aligned}
$$

分别代入 $c=1$ 与 $c=i$，作和差以分离 $c$ 与 $\bar c$ 的系数，得到

$$
\begin{aligned}
C_u(Q,A_jP)&=\sum_i u_{ij}\varepsilon_i C_u(B_iQ,P),\\
\varepsilon_j C_u(Q,B_jP)&=\sum_i\overline{u_{ij}}C_u(A_iQ,P).
\end{aligned}
$$

[Lean 源码 · 对两种复方向取导，分离升、降算子](/?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean&view=source&end=56#L48)

### L58 realInner_X_mul

令 $u=1$，则 $C_1$ 为模型内积。正坐标用 $A_i=X_i,B_i=\partial_i$ 代入 L48。负坐标用 $A_i=-\partial_i,B_i=X_i$，两个负号相消。两种情形都给出 $C_1(Q,X_iP)=C_1(\partial_iQ,P)$。取共轭即得 $\langle v_{X_iP},v_Q\rangle=\langle v_P,v_{\partial_iQ}\rangle$。 [Lean 源码 · 从升降交换得到乘变量与偏导互伴随](/?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean&view=source&end=60#L58)

### L64 realInner_polyVector

真空再生给出 $\langle e,v_Q\rangle=Q(0)$，所以常数多项式 $c$ 的情形是 $\langle v_c,v_Q\rangle=\bar cQ(0)$。每将第一变量乘一个 $X_i$，L58 将它移到第二变量成为 $\partial_i$。对单项式反复使用，再由半双线性对所有多项式求和，得到 Fischer 内积

$$
\langle v_P,v_Q\rangle=(\overline P(\partial)Q)(0).
$$

其中 $\overline P$ 表示只共轭系数。 [引用引理 · Fischer 配对中乘变量转成偏导](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FZerosCostDegree.lean#l169-fockpairing_monomial "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 对第一多项式归纳识别模型内积](/?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean&view=source&end=67#L62)

### L70 denseRange_polyVector

每个真空位移 $U(z)e$ 的所有矩都有限，由真空的有限矩与位移增长界即可得到。对它用加权多项式逼近，在零阶矩即 $L^1$ 范数中得到多项式向量收敛。于是多项式向量的闭线性包包含所有 $U(z)e$。到该闭线性包之商的连续投影在这些位移上为零，由真空位移决定连续算子的引理，投影处处为零。故多项式向量稠密。 [数学证明 · 同一多项式序列在所有矩中逼近](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FMixedFockModel.lean#l89-exists_tendsto_weightednorm) · [数学证明 · 真空位移决定连续算子](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FModel.lean#l208-heisenbergisvacuumhom_ext) · [Lean 源码 · 在多项式闭包之商上用真空生成性](/?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean&view=source&end=75#L69)

### L80 complexLinearPart

将 $u=\begin{pmatrix}a&b\\ c&d\end{pmatrix}$ 按正负坐标分块。定义 $L_u=P_+uP_++P_-\bar uP_-$，其中 $\bar u$ 逐项取共轭。因此 $L_u$ 为块对角矩阵，正块是 $a$，负块是 $\bar d$。 [Lean 源码 · 从两个符号投影取出矩阵块](/?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean&view=source&end=81#L78)

### L86 复线性块的可逆性

实 Weil 余循环公式的右侧为 $1$，故乘子 $\Delta_0(u)=\overline{\det d}$ 非零。Jacobi 补主子式公式与酉逆元关系给出 $\det a=(\det u)\overline{\det d}$，所以正块也有非零行列式。于是 $\det L_u=\det a\cdot\overline{\det d}\ne0$，给出 $L_u$ 的逆。 [引用引理 · 酉矩阵的补主子式](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean#l173-uprincipalminor_compl) · [Lean 源码 · 用非零乘子控制正、负两块的行列式](/?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean&view=source&end=90#L86)

### L92 harmonic_induction

设 $S$ 为复多项式子空间，包含 $1$，且当 $P\in S$ 被所有满足 $r(i,j)$ 的 $\partial_i$ 杀掉时，$X_jP\in S$。给定 $\partial_i\partial_jP=0$ 对每个相关对成立，先将 $P$ 分解成齐次项。二阶偏导降低次数恰二，所以各齐次项仍满足该条件。

对齐次次数归纳。零次项由 $1\in S$ 得到。设次数为 $m>0$。每个 $\partial_jP$ 一来是低一次的调和多项式，因为各偏导交换，故由归纳属于 $S$。二来对每个 $i$ 满足 $r(i,j)$，它被 $\partial_i$ 杀掉，故 $X_j\partial_jP\in S$。Euler 恒等式 $\sum_j X_j\partial_jP=mP$ 及 $m\ne0$ 给出 $P\in S$。再相加各齐次项即得一般情形。 [Lean 源码 · 对齐次次数归纳，并用 Euler 恒等式还原多项式](/?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean&view=source&end=99#L92)

### L105 fockMatrixCoeff_X_mul

假设 $u_{ik}=0$ 当 $d_i\ne d_k$。固定 $j$，令 $I_j=\{i:d_i=d_j,\ \varepsilon_i=\varepsilon_j\}$。另假设同一标签中与 $j$ 异号的每个 $\partial_k$ 都杀掉 $Q$。记 $\ell_k=C_u(X_kQ,P)$、$r_i=C_u(Q,\partial_iP)$。对 $i\in I_j$，应用 L48。若 $\varepsilon_j=1$，用第二式，异号项里的 $A_kQ=-\partial_kQ$ 消失，留下 $r_i=\sum_{k\in I_j}\bar u_{ki}\ell_k$。若 $\varepsilon_j=-1$，用第一式，异号项里的 $B_kQ=\partial_kQ$ 消失，两个负号相消，留下 $r_i=\sum_{k\in I_j}u_{ki}\ell_k$。

两式都是 $r=L_u^*\ell$ 在 $I_j$ 块上的方程，因为 $L_u$ 的正块取 $u$、负块取 $\bar u$。$L_u$ 按标签和签名分块，逆矩阵同样分块。设 $A=L_u^{-1}$，得

$$
C_u(X_jQ,P)=\sum_i\overline{A_{ij}}\,C_u(Q,\partial_iP).
$$

[Lean 源码 · 在同标签同符号块中消去异号导数，再求解线性系统](/?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean&view=source&end=112#L101)

### L121 fockMatrixCoeff_eq_realInner

保留 L105 的分块假设。令 $\mathcal K$ 为被同标签异号的每个 $\partial_i\partial_j$ 杀掉的多项式空间。记 $D=\det u_{--}$、$A=L_u^{-1}$，以 $S_A$ 表示变量代入 $X_j\mapsto\sum_i A_{ij}X_i$。欲证对所有 $P,Q\in\mathcal K$，

$$
C_u(Q,P)=D^{-1}\langle v_{S_A Q},v_P\rangle .
$$

先固定 $Q=1$。真空系数 L41 给出 $P=1$ 时的值。在 L92 的乘变量归纳步，若同标签异号的偏导都杀掉 $P$，则由酉性 $C_u(1,X_jP)=\overline{C_{u^{-1}}(X_jP,1)}$。对 $u^{-1}$ 用 L105，右侧每项含 $\partial_i1=0$，所以这系数为零。目标右侧也为零，因为 $\langle e,v_{X_jP}\rangle=(X_jP)(0)=0$。于是 L92 给出 $Q=1$ 对全部 $P\in\mathcal K$ 的结论。 [Lean 源码 · 用逆酉作用与真空系数建立第一层归纳](/?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean&view=source&end=128#L121)

现在对 $Q$ 用 L92，归纳条件要求公式对所有 $P\in\mathcal K$ 成立。由 L105，$C_u(X_jQ,P)$ 化成 $\sum_i\overline{A_{ij}}C_u(Q,\partial_i P)$。每个 $\partial_i P$ 仍在 $\mathcal K$，可代入归纳假设。再由 L58 把各 $\partial_i$ 移到内积第一变量成为 $X_i$。由于第一变量共轭线性，该和等于 $D^{-1}\langle v_{(\sum_i A_{ij}X_i)S_A Q},v_P\rangle$，也就是 $X_jQ$ 的目标式。两层归纳完成证明。 [Lean 源码 · 把矩阵系数递推和变量代入递推逐项对齐](/?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean&view=source&end=130#L125)

[Lean 源码](/?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean&view=source&end=130#L121)
