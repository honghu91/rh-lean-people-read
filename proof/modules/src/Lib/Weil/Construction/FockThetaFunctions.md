# 从有限 Weil 向量重建全纯 theta 函数

设 $V$ 为标准的正定空间，$f$ 为无穷位数，$n$ 为秩。记 $\Lambda=\widehat{\mathcal O}_E^n$，写 $x_\gamma$ 为有理向量 $\gamma$ 的有限坐标，$r_\gamma$ 为其 Fock 坐标。采用 $B(r,z)=\bar r\cdot z$。 [有限坐标的定义](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FConjugateJetDefs.lean#l17-finiteimage) · [theta 函数与 Gaussian 归一化](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FEntireTheta.lean#l18-spaceentiretheta)

### L19 realImage

将 $\gamma$ 对角嵌入阿代尔，再用实 Fock 坐标归一化。在 $(w,i)$ 处为 $r_\gamma(w,i)=\sqrt{2\pi\operatorname{Im}\Phi_w(\jmath)}\,\Phi_w(\gamma_i)$。 [无穷尺度的定义](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l33-realcoord) · [Lean 源码 · 把实坐标应用到有理向量](/?file=src%2FLib%2FWeil%2FConstruction%2FFockThetaFunctions.lean&view=source&end=19#L17)

### L25 denseRange_finiteImage

$E$ 在有限阿代尔中对角稠密，乘 $\alpha^{-1}$ 是同胚，故每个坐标的有限像仍稠密。取有限坐标积，得到 $E^n$ 的有限像在整个有限阿代尔向量空间稠密。 [Lean 源码 · 逐坐标复合稠密嵌入与 idèle 的乘法](/?file=src%2FLib%2FWeil%2FConstruction%2FFockThetaFunctions.lean&view=source&end=26#L25)

### L32 exists_finiteImage_approx

对有限向量 $F$ 和任意有限坐标 $x$，集合 $x+\Lambda$ 是开邻域。有限 Heisenberg 平移在 $F$ 上局部常值，故使平移值等于 $\varrho(\operatorname{finVec}x)F$ 的集合也是 $x$ 的开邻域。在二者的交中取稠密有限像中的 $x_\gamma$，同时得到 $x_\gamma-x\in\Lambda$ 和所需相等的平移值。 [有限向量的平移局部常值](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFinitePart.lean#l36-spaceislocallyconstant_rho_finvec) · [Lean 源码 · 在两个开条件的交中应用稠密性](/?file=src%2FLib%2FWeil%2FConstruction%2FFockThetaFunctions.lean&view=source&end=35#L32)

### L37 vecAtPoint_eq_adelicSum

标准空间的标架为恒等。因此有理向量在该点的阿代尔坐标是对角嵌入。把 $r_\gamma$ 与 $x_\gamma$ 分别乘回无穷及有限的尺度，再组合成阿代尔向量，恰恢复这个嵌入。 [Lean 源码 · 对照阿代尔和的两个分量](/?file=src%2FLib%2FWeil%2FConstruction%2FFockThetaFunctions.lean&view=source&end=38#L37)

### L43 entireTheta_translate_finiteImage

记 $R_x=\varrho(\operatorname{finVec}x)$，$\Theta_F(y)$ 为 theta 截面值除以 $e^{-\|y\|^2/2}$。计算 $\Theta_{R_{x_\gamma}F}(y)$ 时，实向量与有限位移的 Heisenberg 交叉因子是 $1$。把有限位移和实坐标 $r_\gamma$ 合成有理位移，利用有理准周期性，把取值点送回实坐标 $y-r_\gamma$。所生实相位为 $\exp((B(r_\gamma,y)-B(y,r_\gamma))/2)$。Gaussian 的比为 $\exp(\operatorname{Re}B(r_\gamma,y)-\|r_\gamma\|^2/2)$。相乘给

$$
\Theta_{R_{x_\gamma}F}(y)
=\exp\!\left(B(r_\gamma,y)-\tfrac12\|r_\gamma\|^2\right)
\Theta_F(y-r_\gamma)
= (U_{-r_\gamma}\Theta_F)(y),
$$

其中 $U$ 是复 theta 平移。 [有理位移的准周期性](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FPairDefs.lean#l175-spaceapply_vecatpoint_add) · [Lean 源码 · 合并有限平移、实相位和 Gaussian 比](/?file=src%2FLib%2FWeil%2FConstruction%2FFockThetaFunctions.lean&view=source&end=48#L40)

### L55 semichar_finiteImage

令 $c_0$ 为 Weil 数据中满足 $c_0+\bar c_0=1$ 的整数，$b$ 逐无穷位点乘 $\overline{\Phi_w(c_0)}$。把阿代尔 Heisenberg 因子应用于两个有理向量 $c_0\gamma,\gamma$，其全局值为 $1$。有限因子是 $\psi_0(\tfrac12 c_0\,\overline{x_\gamma}\cdot x_\gamma)$，即半特征 $\operatorname{sc}(x_\gamma)$。无穷因子为

$$
\exp\!\left(\tfrac12(B(r_\gamma,c_0r_\gamma)-B(c_0r_\gamma,r_\gamma))\right)
=\exp\!\big(\pi i E_B(b(-r_\gamma),-r_\gamma)\big),
$$

这里 $c_0$ 在实坐标处表示各自的嵌入值，$E_B$ 是 Riemann 形式。后者是规范乘子 $\chi(-r_\gamma)$，所以 $\operatorname{sc}(x_\gamma)=\chi(-r_\gamma)^{-1}$。 [有理对上的阿代尔因子为 $1$](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FThetaFunctional.lean#l189-spacebeta_vecatpoint_eq_one) · [Lean 源码 · 展开实有限分解和规范乘子](/?file=src%2FLib%2FWeil%2FConstruction%2FFockThetaFunctions.lean&view=source&end=59#L52)

### L64 Space.exists_entireTheta_eq

设 $d$ 有限整且 $d\bar d=N\in\mathbb N_{>0}$。给定整个函数 $S$，假设它被 $-r_{\bar d\gamma}$ 的规范化 theta 平移固定，只要 $x_\gamma\in\Lambda$。要构造有限向量 $F$ 使 $\Theta_F=S$，并给出 $F$ 的真空正交展开。

**以真空产生正极化的 theta 空间。** 映射 $T:F\mapsto\Theta_F$ 复线性且单射，因为在实截面消失的 Weil 向量为零。取满格

$$
L=\{-r_{\bar d\gamma}:x_\gamma\in\Lambda\}.
$$

它是数域格经非零坐标缩放得到的满秩实格。真空 $v_0$ 的像非零且全纯。由于 $\bar d$ 也整，对于格中的平移，归一化有限 Heisenberg 算子固定真空。半特征乘积公式将该固定性送到实端，故 $Tv_0$ 满足 $U_a(Tv_0)=\chi(a)Tv_0$ 对 $a\in L$ 成立。将平移复合公式应用于非零 $Tv_0$，得到 $\chi$ 在 $L$ 上的 Appell–Humbert 半特征关系。$B$ 为标准正 Hermite 形式，从而给正 Riemann 形式。 [实截面的单射性](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FEntireTheta.lean#l22-spaceeq_zero_of_realvec) · [有限整平移固定真空](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l131-spacefinheisop_vacelem) · [Lean 源码 · 构造周期格及其非零 theta 向量](/?file=src%2FLib%2FWeil%2FConstruction%2FFockThetaFunctions.lean&view=source&end=87#L68)

**用对偶平移求出有限坐标。** 对 $a\in L^\vee$，某个非零整数倍 $m a$ 属于 $L$。因 $E^n$ 可除以 $m$，选 $\gamma_a$ 使 $a=-r_{\gamma_a}$，记 $x_a=x_{\gamma_a}$。$U_a$ 保持 theta 空间，$U_l$ 对 $l\in L$ 在该空间上为标量 $\chi(l)$，故二者作用到 $Tv_0$ 时对易。用有限平移对应公式传回，取 $l=-r_{\bar d\gamma}$ 且 $x_\gamma\in\Lambda$，有限 Heisenberg 交换子为

$$
\psi_0\big(\overline{x_\gamma}\cdot d x_a\big)=1.
$$

这是因为有限平移与规范化有限平移只差非零标量，且平移后的真空非零。有理有限像在开格 $\Lambda$ 内稠密，连续性将该式延拓到 $\Lambda$ 的所有测试向量。由有限格的自对偶性，$d x_a\in\Lambda$。 [有限平移的交换子](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l111-spacefinheisop_comm) · [整格的自对偶性](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteVacuum.lean#l62-stdlatticemem_stdlattice_iff_psi%E2%82%80) · [Lean 源码 · 从双格代表元和交换子得到有限整性](/?file=src%2FLib%2FWeil%2FConstruction%2FFockThetaFunctions.lean&view=source&end=97#L88)

**取上面的有限模型原像。** 规范化平移条件等价于 $S$ 属于 $(L,B,\chi)$ 的 theta 空间。由正极化 theta 群的不可约性，$Tv_0$ 的对偶格平移张成该空间。每个平移从有限部分中的 $R_{x_a}v_0$ 经 $T$ 得到，故整个空间在 $T$ 的有限部分像中，存在 $F$ 使 $TF=S$。 [对偶平移张成正极化 theta 空间](/proof/notes?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean#l204-isappellhumbertthetaspace_le_of_thetashift_mem) · [Lean 源码 · 在有限部分像中取 $S$ 的原像](/?file=src%2FLib%2FWeil%2FConstruction%2FFockThetaFunctions.lean&view=source&end=101#L98)

**将 theta 群的正交公式传回。** 取代表集 $J=L^\vee/N L^\vee$，其基数为 $N^{2fn}$，因为满格实秩为 $2fn$。对任意 $a\in L^\vee$ 有 $N a=-r_{\bar d d\gamma_a}\in L$，用的是 $d x_a\in\Lambda$。故任意双格平移按代表元模 $L$ 重新排列 $J$。对 $Tv_0,TF$ 应用 theta 群正交公式，令 $m=\sqrt{[L^\vee:L]}$ 取其整数值，得

$$
m\sum_{a\in J} (U_{-a}TF)(z)(U_aTv_0)(w)
=|J|\,(Tv_0)(z)(TF)(w).
$$

先固定 $z$，用有限平移公式和 $T$ 的单射性取消 $w$ 中的 $T$，再对对应的 Weil 向量应用任意线性泛函 $\ell$。对 $z$ 中的 $T$ 再用单射性，便得

$$
\sum_{a\in J} m\,\ell(R_{x_a}v_0) R_{-x_a}F
=|J|\ell(F)v_0.
$$

连同每个 $d x_a$ 的整性和 $|J|$ 的计算，这正给出要求的真空展开。 [真空展开的各项条件](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FConjugateJetDefs.lean#l30-spacevacuumexpansion) · [theta 群的 Schur 正交公式](/proof/notes?file=src%2FLib%2FShimura%2FGoodReduction%2FThetaOrthogonality.lean#l209-isappellhumbertsum_shift_mul_shift) · [Lean 源码 · 验证代表集并两次用单射性](/?file=src%2FLib%2FWeil%2FConstruction%2FFockThetaFunctions.lean&view=source&end=112#L102)

[Lean 源码](/?file=src%2FLib%2FWeil%2FConstruction%2FFockThetaFunctions.lean&view=source&end=112#L64)
