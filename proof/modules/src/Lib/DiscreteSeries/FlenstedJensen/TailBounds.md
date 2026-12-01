# 离散级数系数的 Lipschitz 界与 Haar 尾积分

设矩阵大小 $N\ge1$，参数 $\ell$ 满足大间隙条件，且 $|\ell_i|\le L$。记 $\psi$ 为最低 $K$ 型系数，$d$ 为形式次数，$\beta=N+L+1$。矩阵用算子范数。以下由 $\psi$ 在单位元附近的下界推出范数球体积和尾积分的估计。 [数学证明 · 从范数球增长推出尾积分](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FRegularRepL2.lean#l66-integral_decay_le)

### L18 norm_dsCoeff_sub_le

对 $x,g$ 属于对角形式的酉群，令 $A=g-I$。若 $\|A\|\ge1$，用 $|\psi|\le1$ 立刻有 $|\psi(xg)-\psi(x)|\le2\le100\beta^5\|A\|$。以下设 $\|A\|<1$。在 $0\le t\le1$ 取

$$
B_t=I+\frac{1-t}{2}A,\qquad
C_t=\left(I+\frac{1+t}{2}A\right)B_t^{-1}=I+tAB_t^{-1}.
$$

$B_t$ 可逆且 $\|B_t^{-1}\|\le2$。由 $g^*Jg=J$ 得 $A^*J+JA=-A^*JA$，所以 $(I+sA)^*J(I+sA)=J+(s^2-s)A^*JA$。取 $s=(1\pm t)/2$ 得分子与分母有同一 Gram 矩阵，故 $C_t$ 保持 $J$，连接 $I$ 和 $g$。 [Lean 源码 · 构造留在酉群内的连接曲线](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FTailBounds.lean&view=source&end=30#L16)

对 $C_t=I+tAB_t^{-1}$ 求导，得

$$
C_t'=AB_t^{-1}+\frac{t}{2}AB_t^{-1}AB_t^{-1}.
$$

于是 $\|C_t'\|\le4\|A\|$。又 $\|C_t^{-1}\|=\|C_t\|\le3$，所以右导数因子 $X_t=C_t^{-1}C_t'$ 的范数至多 $12\|A\|$。系数生成元的向量范数为一，按滤过的一阶导数界，$X_t$ 作用后的向量范数至多 $(N+1)^4(L+N+1)\|X_t\|$。系数求值的模由向量范数控制，故沿 $xC_t$ 的系数导数模至多 $12\beta^5\|A\|$。在 $[0,1]$ 上积分，就得到题述的 $100\beta^5\|g-I\|$ 上界。 [一阶右导数的滤过范数界](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirGrowth.lean#l68-hcparamiskhighestnorm_apply_le_of_mem_filtration) · [引用引理 · 生成元的范数与系数求值界](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FSchurOrthogonality.lean#l164-isunitarycasimirge_dsaction) · [Lean 源码 · 比较逆、曲线导数和系数导数的界](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FTailBounds.lean&view=source&end=42#L31)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FTailBounds.lean&view=source&end=42#L18)

### L44 half_le_norm_dsCoeff

设 $\beta'\ge N+L+1$ 且 $\|g-I\|\le(200(\beta')^5)^{-1}$。上一条在 $x=I$ 上给出 $|\psi(g)-1|\le100(N+L+1)^5/(200(\beta')^5)\le1/2$。由反三角不等式，$|\psi(g)|\ge1/2$。 [Lean 源码 · 用单位元处的值和 Lipschitz 界取得非零下界](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FTailBounds.lean&view=source&end=47#L44)

### L49 measure_ball_le_integral_dsCoeff

设 $j:S\to U(\operatorname{diag}\varepsilon)$ 是群同态，$\nu$ 右不变，且 $|\psi(j(s))|^2$ 可积。取 $D=200\beta^5$。由 L44，在 $\|j(s)-I\|\le1/D$ 上有 $4|\psi(j(s))|^2\ge1$，所以小球的测度至多 $\int_S4|\psi(j(s))|^2d\nu(s)$。对 $R\ge1$，用范数球覆盖引理，取 $K=2000\beta^6R^2\ge3DR^2$，得

$$
\nu\{s:\|j(s)\|\le R\}
\le (2000\beta^6R^2)^{2N^2}\int_S4|\psi(j(s))|^2\,d\nu(s).
$$

[单位元附近系数的半下界](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FTailBounds.lean#l44-half_le_norm_dscoeff) · [数学证明 · 由小邻域覆盖整个范数球](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHaar%2FRegularRepL2.lean#l39-measure_ball_le_covering) · [Lean 源码 · 用系数的平方积分控制小球体积](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FTailBounds.lean&view=source&end=55#L49)

### L59 integral_tail_le

把上一条用于酉群及其恒等同态。由形式次数 $d$ 为正且定义为系数平方积分的倒数，有 $\int |\psi|^2=1/d$。于是对 $u(g)=\|g\|\ge1$ 有

$$
\operatorname{vol}\{u\le R\}\le (2000\beta^6 R^2)^{2N^2}\frac{4}{d}.
$$

若整数 $c>8N^2$，则 $c/(c-4N^2)\le2$。对 $u^{-c}$ 作分层积分，代入上述次水平集体积，再乘 $d\,2^c$，得到

$$
\int d\left(\frac2{\|g\|}\right)^c\,dg
\le 8(2000\beta^6)^{2N^2}2^c .
$$

因此这个衰减函数可积，所需常数也显式给出。 [形式次数的定义](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean#l118-hcparamformaldegree) · [形式次数为正](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FCuspKernel%2FSchurOrthogonality.lean#l104-formaldegree_pos) · [数学证明 · 将次水平集的多项式体积界积分](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l97-integral_rpow_neg_le_of_layers) · [Lean 源码 · 用形式次数归一小球控制并应用分层公式](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FTailBounds.lean&view=source&end=66#L57)
