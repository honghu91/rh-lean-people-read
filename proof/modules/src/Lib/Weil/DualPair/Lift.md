# theta 核的增长、提升与交换积分

设 $K$ 是双对偶 $S,T$ 的 theta 核数据，$\omega_K$ 为双群表示，$\theta_K$ 为连续线性泛函。记 $\Theta_\phi(g,h)=\theta_K(\omega_K(g,h)\phi)$。两侧商测度来自各自的有理自守商。 [数学证明 · 双对偶核含有理不变泛函与群作用](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairReal.lean#l88-pairthetaker)

适度增长的算子界来自把短各向同性格向量沿无穷位伸缩后，再取有理代表。 [数学证明 · 有理平移后的算子范数高度界](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean#l61-thetakernelexists_rat_norm_le_height)

### L22 Space.lift

给定数据 $\phi$，将源函数 $y$ 提升为目标函数

$$
\operatorname{Lift}_K(\phi,y)(h)
=\int_{[S]}\Theta_\phi(g,h)y(g)\,dg .
$$

后文 L88 验证快速衰减源函数时被积函数可积。 [Lean 源码 · 在源自守商上定义 theta 提升](/?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean&view=source&end=22#L20)

### L27 Space.ModerateWeight

从一个阿代尔空间到另一个的适度权重数据包含连续函数 $M$ 和连续映射 $j$。要求 $M$ 自身适度增长，并有常数 $C$ 使 $\operatorname{ht}(j(g))\le C\,\operatorname{ht}(g)$。 [Lean 源码 · 定义权重函数及映射的高度控制](/?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean&view=source&end=29#L24)

### L35 lift_mul_right

由 $\omega_K(g,hk)=\omega_K(g,h)\omega_K(1,k)$，核在目标点 $hk$ 的值等于以 $\omega_K(1,k)\phi$ 作数据时在 $h$ 的值。对源变量积分得到目标右平移公式。 [Lean 源码 · 将目标右平移移到核数据上](/?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean&view=source&end=35#L34)

### L41 ThetaKernel.swap

交换输入群的次序，令 $\omega_{K^{\rm swap}}(h,g)=\omega_K(g,h)$，仍用 $\theta_K$。交换是乘积群同构，连续性与两侧有理不变性也交换，故构成反向的核。 [Lean 源码 · 交换双群作用而沿用原 theta 泛函](/?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean&view=source&end=42#L39)

### L45 ThetaKernel.theta_rat_mul

若 $\gamma\in S(E)$，则 $\omega_K(\gamma g,h)=\omega_K(\gamma,1)\omega_K(g,h)$。theta 泛函在有理左因子下不变，所以 $\Theta_\phi(\gamma g,h)=\Theta_\phi(g,h)$。 [Lean 源码 · 在核值中用有理不变性消去源左因子](/?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean&view=source&end=46#L44)

### L49 ThetaKernel.isAutomorphic

固定目标点 $h$。核是连续函数，且 L45 给出左有理不变性。若源有限开子群 $L$ 的每个 $\omega_K((1,k),1)$ 都固定 $\phi$，则 $g$ 右乘 $(1,k)$ 时可将算子移到数据上，核值不变。因此它满足源侧自守函数的连续、左有理及右开层不变条件。 [Lean 源码 · 由数据的开稳定子验证自守性](/?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean&view=source&end=50#L48)

### L56 ThetaKernel.moderate_growth

有理化的算子范数定理保证，对所有足够大的指数 $A$，可把任意目标群元 $h$ 左乘一个有理元 $\delta$，使 $\|\omega_K(1,\delta h)\|\le 2^A\operatorname{ht}_T(h)^A$。对交换核同样可为源群元 $g$ 选有理元 $\gamma$，使 $\|\omega_K(\gamma g,1)\|\le 2^A\operatorname{ht}_S(g)^A$。取一个同时适用的 $A$。

由 $\theta_K$ 在两侧有理点下不变，核值可在 $(\gamma g,\delta h)$ 处计算。将此表示算子按两群因子复合，取算子范数，再用 $\theta_K$ 有界，得

$$
|\Theta_\phi(g,h)|
\le 2^{2A}\|\theta_K\|\|\phi\|(\operatorname{ht}_S(g)\operatorname{ht}_T(h))^A.
$$

[引用引理 · 有理平移后的算子范数高度界](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean#l61-thetakernelexists_rat_norm_le_height) · [Lean 源码 · 同时选择两侧的有理平移并相乘算子界](/?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean&view=source&end=62#L52)

### L64 ThetaKernel.isModerate

固定 $\phi,h$ 后，L56 的目标高度因子和 $\|\phi\|$ 都是常数。剩下的源高度幂给出 $g\mapsto\Theta_\phi(g,h)$ 的适度增长。 [Lean 源码 · 固定目标群元后读取源端适度增长](/?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean&view=source&end=65#L64)

### L71 ThetaKernel.fixesLeft_lift

若 $\delta\in T(E)$，则 $\Theta_\phi(g,\delta h)=\Theta_\phi(g,h)$，由 $\theta_K$ 的目标有理不变性。两个提升在每个 $g$ 上有同一被积函数，所以提升左目标有理不变。 [Lean 源码 · 在积分中消去目标有理左因子](/?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean&view=source&end=71#L71)

### L73 ThetaKernel.lift_equivariant

设 $y$ 自守。以 $y_k(g)=y(gk)$ 记源右平移。等式右侧用数据 $\omega_K(k,l)\phi$ 后，核为 $\Theta_\phi(gk,hl)$，于是整个被积函数为 $\Theta_\phi(gk,hl)y(gk)$。它来自一个源商函数的同一右平移。源商测度右不变，换元得

$$
\operatorname{Lift}_K(\phi,y)(hl)
=\operatorname{Lift}_K(\omega_K(k,l)\phi,y_k)(h).
$$

[商测度下的右平移换元](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FPetersson.lean#l141-spaceintegral_comp_mul_right) · [Lean 源码 · 识别核与源函数的共同右平移，再在源商换元](/?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean&view=source&end=75#L73)

### L77 ThetaKernel.lift_omega_left

在 L73 令目标右因子为 $1$、源右因子为 $k^{-1}$，并将数据取为 $\omega_K(k,1)\phi$。表示乘法性消去两个逆算子，得 $\operatorname{Lift}_K(\omega_K(k,1)\phi,y)=\operatorname{Lift}_K(\phi,y_{k^{-1}})$。 [Lean 源码 · 用源逆平移转移数据的源侧作用](/?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean&view=source&end=78#L77)

### L84 ThetaKernel.exists_norm_theta_mul_le

取 L56 的增长指数 $A$。源函数 $y$ 快速衰减，故 $|y(g)|\operatorname{ht}_S(g)^A$ 在所有 $g$ 上有统一上界。乘入核的增长估计，得到某 $C$ 使 $|\Theta_\phi(g,h)y(g)|\le C\|\phi\|\operatorname{ht}_T(h)^A$。 [Lean 源码 · 用源函数的快速衰减少去源端高度增长](/?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean&view=source&end=86#L84)

### L88 ThetaKernel.integrable_theta_mul

固定 $\phi,h$，核在源端适度增长。它与快速衰减的 $y$ 相乘后仍快速衰减，因为可在 $y$ 的任意阶界中额外留出核的增长阶。两函数都连续，乘积属于源商测度下可积的快速衰减连续函数。 [引用引理 · 连续快速衰减函数的可积性](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FDefinite.lean#l54-spaceisrapidintegrable) · [Lean 源码 · 将核的增长界与源函数衰减结合](/?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean&view=source&end=89#L88)

### L93 ThetaKernel.liftBilin

每个源点的核对数据 $\phi$ 线性，被积函数还对源函数 $y$ 线性。L88 保证所有需要相加的积分可积，因此逐个目标点用积分线性，得到从数据和快速衰减函数到目标函数的双线性映射。 [Lean 源码 · 用可积性证明两个变量上的线性](/?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean&view=source&end=96#L91)

### L100 ThetaKernel.exists_clm_lift

固定 $y,h$，考虑源点 $g$ 处的有界泛函 $y(g)\,\theta_K\circ\omega_K(g,h)$。对每个向量 $\phi$，其值随 $g$ 可积，由 L88。用按向量取值的强算子积分，得到连续线性泛函 $L_h$。其在 $\phi$ 的值恰为提升积分 $\operatorname{Lift}_K(\phi,y)(h)$。 [数学证明 · 强算子积分的按向量求值公式](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean#l74-strongintegral_apply) · [Lean 源码 · 将提升值作为强积分所得连续泛函](/?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean&view=source&end=102#L98)

### L107 ThetaKernel.integrable_prod_weightFn

设 $F$ 在 $U$ 上快速衰减，$w=(M,j)$ 为到 $T$ 的适度权重数据。对固定 $\phi$，L84 控制

$$
|\Theta_\phi(g,j(u))y(g)|\le C\|\phi\|\operatorname{ht}_T(j(u))^A
\le C'\|\phi\|\operatorname{ht}_U(u)^A .
$$

由于 $M$ 适度增长，$M(u)F(u)$ 仍快速衰减，所以乘 $\operatorname{ht}_U(u)^A$ 后有统一界。故双变量函数 $M(u)F(u)\Theta_\phi(g,j(u))y(g)$ 连续可测且有界。在有限体积的两侧商测度之积下可积。 [Lean 源码 · 用目标映射的高度界和第二个快速衰减函数得到统一支配](/?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean&view=source&end=112#L104)

### L117 ThetaKernel.integral_lift_eq_integral_descent

设 $y,y'$ 都快速衰减。在 L107 取 $U=T$、$M=1$、$j$ 为恒等，得到 $y'(h)\Theta_\phi(g,h)y(g)$ 在积商测度下可积。Fubini 交换积分次序后，先对 $h$ 的积分就是交换核作用于 $y'$ 的提升。于是

$$
\int_{[T]}y'(h)\operatorname{Lift}_K(\phi,y)(h)\,dh
=\int_{[S]}y(g)\operatorname{Lift}_{K^{\rm swap}}(\phi,y')(g)\,dg .
$$

[Lean 源码 · 验证双变量可积后以 Fubini 交换两个提升](/?file=src%2FLib%2FWeil%2FDualPair%2FLift.lean&view=source&end=120#L114)
