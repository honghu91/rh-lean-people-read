# 双系数积分的相位与单位元邻域

### L19 HCParam.phase

给定两个参数 $l,k$，写其最低紧型权的对角矩阵为 $\Lambda,\Lambda'$。矩阵对 $(X,Y)$ 的线性相位是 $\operatorname{tr}(\Lambda X)-\operatorname{tr}(\Lambda'Y)$。 [Lean 源码 · 两个权迹的差](/?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean&view=source&end=20#L17)

### L24 IsSteep

指标写成 $X\sqcup\{0,\ldots,M-1\}$。在 $X$ 上符号为正，最低紧型权为零。在补块上符号为 $(-1)^i$，最低紧型权严格递减且落在 $[-3B,-B]$。 [Lean 源码 · 零权块与陡峭权块的条件](/?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean&view=source&end=29#L22)

### L33 subOnePair

若 $j(s)=(g,g')$，则 $\operatorname{subOnePair}(s)=(g-I,g'-I)$，即两矩阵离开各自单位元的增量。 [Lean 源码 · 两个单位元增量](/?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean&view=source&end=33#L31)

### L37 HCParam.laplaceIntegrand

被积函数取离散级数系数的乘积 $\theta(s)=\psi_l(g)\,\overline{\psi_k(g')}\exp(-\phi(s))$。最后的因子将给定相位 $\phi$ 扣除。 [Lean 源码 · 双系数与相位因子](/?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean&view=source&end=37#L35)

### L42 IsTwoFactor

除左侧陡峭条件外，要求对两个增量取权迹差等于纯虚可加函数 $\phi$，并要求普通迹相等。右侧权非负，有异号可比时至多 $3B$，$X$ 的像仍是正号零权块。最后，任意 $u\in U(X)$ 必须有同一个群元，使两个分量分别在各自的 $X$ 块上按 $u$ 作用，在补块上恒等。 [Lean 源码 · 相位、迹和共同对角块的假设](/?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean&view=source&end=50#L39)

### L54 exists_unitary_sub_one_eq_inclMatrix

设 $Q$ 是 $X$ 的坐标包含，取 $g=I+Q(u-I)Q^*$。在 $X$ 上它是 $u$，在补块上恒等。因 $X$ 的符号全正且 $u^*u=I$，两块分别保持签名型，故 $g$ 属于所需签名酉群。 [Lean 源码 · 在正号块中嵌入酉矩阵](/?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean&view=source&end=57#L54)

### L59 norm_sq_add_re_trace_le

以下矩阵范数为 Frobenius 范数。设 $J=\operatorname{diag}(\epsilon)$，$X=g-I$，由签名酉条件得 $g^{-1}=Jg^*J$。实对角权 $w$ 的矩阵与 $J$ 交换，因此逆矩阵的加权迹与原加权迹共轭，故

$$
2\operatorname{Re}\operatorname{tr}(\operatorname{diag}(w)X)
=\operatorname{Re}\operatorname{tr}\bigl(\operatorname{diag}(w)(g-I)(I-g^{-1})\bigr).
$$

又 $I-g^{-1}=-JX^*J$，所以加上 $a\|\operatorname{diag}(v)X\|^2$ 后，第 $(i,j)$ 项的系数是 $a v_i^2-\epsilon_i\epsilon_j w_i$。同号时由假设至多为零。异号时至多 $2w_i\le2C$。按项求和，右边就是异号块范数平方的 $2C$ 倍。 [Lean 源码 · 用酉逆矩阵恒等式逐项比较](/?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean&view=source&end=68#L59)

### L72 IsTwoFactor.phase_logOneAdd

写 $X_s=\operatorname{subOnePair}(s)$，令 $L$ 为权迹差。因 $X_{st}=X_s+X_t+X_sX_t$ 且 $\phi$ 可加，有 $L(X_s(1+X_t))=\phi(s)$。归纳在左边增加 $X_s$ 的幂。用 $X_s(1+X_t)=(1+X_{st})-(1+X_t)$，增加一次以后等于两个相同值之差，所以 $L(X_s^{i+1}(1+X_t))=0$ 对 $i\ge1$ 成立。取 $t=1$，得到所有二阶及更高次幂的权迹差为零。 [Lean 源码 · 相位可加消去高次项](/?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean&view=source&end=77#L72)

两增量的范数均至多 $1/2$，所以对 $0\le r\le1$，$(I+rX_s)^{-1}X_s$ 的几何级数一致收敛。取 $L$ 后只留下首项 $L(X_s)=\phi(s)$，积分即得矩阵对数的权迹差也等于 $\phi(s)$。 [Lean 源码 · 反演级数与矩阵对数](/?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean&view=source&end=84#L78)

[Lean 源码](/?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean&view=source&end=84#L72)

### L88 dsCoeff_mul_eq_of_zero_weight_block

设 $k$ 只在正号零权坐标上作用。在每个权阈值的主子式中，这块要么全包含，要么全排除。包含时乘上 $\det k$，与权子式定义的归一化行列式相消。排除时主子式直接保持。所以左乘 $k$ 不改变最低紧型的权子式函数。由于 $k$ 在紧群中且按符号分块，Flensted–Jensen 公式的分母也保持，得 $\psi_l(kg)=\psi_l(g)$。而 $\Lambda(k-I)=0$ 来自零权。 [Lean 源码 · 零权块保持权子式与系数](/?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean&view=source&end=100#L88)

令 $t=kg$，在逐项矩阵不等式中取 $a=C=1$，$v=w=1$。其右侧为 $t$ 的异号块范数平方的两倍。左乘通常酉的块对角矩阵 $k$ 保持该范数，因此右侧也可由 $g$ 的异号块计算。 [Lean 源码 · 将带迹不等式用于乘积](/?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean&view=source&end=100#L97)

### L102 norm_dsCoeff_pow_four_le

写 $g=D+O$，$D$ 为同号的块对角部分，$O$ 为异号部分。签名酉等式的同号块给 $D^*D=I+O^*O$。令 $\lambda_i\ge0$ 为 $O^*O$ 的特征值，则

$$
|\det D|^2=\prod_i(1+\lambda_i)\ge1+\sum_i\lambda_i=1+\|O\|^2 .
$$

再用大间距下的离散级数衰减 $|\psi_l(g)|^2|\det D|^h\le1$，平方并代入行列式下界，得 $|\psi_l(g)|^4\le(1+\|O\|^2)^{-h}$。 [Lean 源码 · 特征值乘积和签名酉恒等式](/?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean&view=source&end=114#L102) · [大间距的系数衰减](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiDecay.lean#l20-norm_dscoeff_sq_mul_det_pow_le_one)

### L119 IsTwoFactor.exists_near_one

写 $j(s)=(g,g')$。设 $B\ge1$、$0<r\le1/100$，且两者异号块的 Frobenius 范数平方之和至多 $r^2$。令 $Q$ 为左侧 $X$ 块的包含，$R=I-QQ^*$，$c=R(g-I)$。在逐项不等式中取左权 $-\Lambda$、二次项 $B\|c\|^2$，右权 $\Lambda'$、二次项为零。由相位纯虚，两加权实迹相加时抵消。相加两不等式并除以 $B$，得到 $\|c\|^2\le6r^2$。再在左侧取二次系数 $-1$，权取补块的负指标函数，得 $-2\operatorname{Re}\operatorname{tr}c\le\|c\|^2$。 [逐项比较 Frobenius 范数与迹](/proof/notes?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean#l59-norm_sq_add_re_trace_le) · [Lean 源码 · 加权实迹相消与补块估计](/?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean&view=source&end=132#L123)

**构造共同的零权块变换。** 令 $W=(I+c/2)^{-1}$，$N=(g-I)WQ$，$v=WQ=Q-\frac12 RN$。将 $g^*Jg=J$ 的增量形式夹在 $v^*$ 和 $v$ 之间，得 $v^*JN+N^*Jv+N^*JN=0$。用 $JQ=Q$、$JR=RJ$ 代入，等式化为

$$
Q^*N+N^*Q+N^*QQ^*N=0.
$$

故 $u=I+N^*Q$ 酉。共同对角块条件给 $s_0$，使其两个分量都在各自零权块上按 $u$ 作用。上一条证明两个系数在左乘 $s_0$ 后保持，又因 $\phi(s_0)=0$，故 $\theta(s_0s)=\theta(s)$。 [Lean 源码 · 矩阵反演及构造共同酉元](/?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean&view=source&end=148#L133)

**控制两个新增量。** 写 $T,T'$ 为 $j(s_0s)$ 的两个单位元增量。$T$ 的补行与 $c$ 相同。分块写 $g=\left(\begin{smallmatrix}A&B_1\\ C_1&D_1\end{smallmatrix}\right)$，则 $I+Q^*N=A-B_1(D_1+I)^{-1}C_1$，其伴随为 $u$。所以 $\operatorname{tr}(c-T)=\operatorname{tr}((T-c)(W-I))$。由 $\|W-I\|\le\|c\|$，实部至多 $(\|T\|+\|c\|)\|c\|$。普通迹条件给 $\operatorname{tr}T=\operatorname{tr}T'$，上一条的不等式分别控制 $\|T\|^2+2\operatorname{Re}\operatorname{tr}T$ 和 $\|T'\|^2+2\operatorname{Re}\operatorname{tr}T'$。代入 $\|c\|^2\le6r^2$ 和异号块界，两者都有

$$
\|T_i\|^2\le20r^2+2\sqrt6\,r\|T\|,\qquad T_i\in\{T,T'\}.
$$

先对 $T$ 解二次不等式，得 $\|T\|\le10r$，再代回得到 $\|T'\|\le10r$。所取 $s_0s$ 就是所求代表。 [Lean 源码 · 迹等式及两个 Frobenius 范数界](/?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean&view=source&end=148#L141)

[Lean 源码](/?file=src%2FNew%2FDiscreteSeries%2FTwoFactorSetup.lean&view=source&end=148#L119)
