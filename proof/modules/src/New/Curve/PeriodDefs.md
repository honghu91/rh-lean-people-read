# 曲线周期及 theta 导数的归一化尺度

### L13 Parameters.vacuumRoot

令 $f$ 为 $E$ 的无穷位数。取有限真空乘子 $\chi_{\rm fin}(\alpha)$ 的逆的主 $f$ 次根，记为 $s_0$。[Lean 源码 · 用复主幂定义](/?file=src%2FNew%2FCurve%2FPeriodDefs.lean&view=source&end=13#L11)

### L19 Parameters.norm_gal_vacuumRoot

由有限乘子的幂公式及范数等式，存在 $k>0$ 使 $\chi_{\rm fin}(\alpha)^k\in K$。因 $s_0^f=\chi_{\rm fin}(\alpha)^{-1}$，固定 $K$ 的 $\sigma$ 固定 $s_0^{fk}$，所以 $|\sigma(s_0)|=|s_0|$。特征标的相位部分模一，故 $|s_0|^{2f}=|\alpha|_{\mathbb A}$。若 $y$ 是相对不同理想的指定生成元，$\alpha\bar\alpha y$ 在所有有限位点的分量均为单位。用乘积公式和共轭对局部绝对值乘积的不变性，得 $|\alpha|_{\mathbb A}^2=\prod_{v\mid\infty}|y|_v$。将右边写成根判别式的幂，再取正根，得

$$
|\sigma(s_0)|^2=\frac{\operatorname{rd}(E)}{\sqrt d}.
$$

这里 $\operatorname{rd}(E)$ 是 $E$ 的根判别式。 [有限乘子的幂公式](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean#l70-weildataexists_chifin_pow_eq_prod) · [无穷位乘积等于相对范数](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l249-parametersprod_phi_eq_norm) · [相对不同理想生成元与有限位点的单位条件](/proof/notes?file=src%2FNew%2FData%2FWeilDataOfE.lean#l211-parametersv_alpha_mul_reldifferentgen) · [根判别式的乘积公式](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l358-parametersprod_varpi_eq_rootdiscr_pow) · [Lean 源码 · 固定幂与相对微分理想的计算](/?file=src%2FNew%2FCurve%2FPeriodDefs.lean&view=source&end=30#L17)

### L33 Parameters.cmCurve

在虚二次域 $K=\mathbb Q(\sqrt{-d})$ 上，选择格为整数环的一个复数倍的 CM 曲线数据。 [具有指定缩放理想格的 CM 曲线](/proof/notes?file=src%2FLib%2FCM%2FSigma%2FCurveTheta.lean#l198-quadfieldexists_latticemodule_eq_scaledideal) · [Lean 源码 · 选择 CM 格模型](/?file=src%2FNew%2FCurve%2FPeriodDefs.lean&view=source&end=34#L32)

### L37 Parameters.Ω₀

沿用 L33 的选择，取格 $\Omega_0\mathcal O_K$ 中的非零缩放周期 $\Omega_0$。[Lean 源码 · 从同一存在定理取周期](/?file=src%2FNew%2FCurve%2FPeriodDefs.lean&view=source&end=38#L36)

### L41 Parameters.areaScale

取正平方根 $\sqrt{2\pi/\sqrt d}$，因其非零，将其作为复数单位使用。[Lean 源码 · 正面积尺度](/?file=src%2FNew%2FCurve%2FPeriodDefs.lean&view=source&end=42#L40)

### L46 Parameters.periodFactor

令 $u_0$ 为给该 CM 曲线选出的 Chowla–Selberg 归一化单位，定义 $s_1=s_0/u_0$。 [Chowla–Selberg 归一化](/proof/notes?file=src%2FLib%2FCM%2FFormalGroup%2FFormalHeight.lean#l82-cmlatticechowla_selberg) · [Lean 源码 · 周期因子](/?file=src%2FNew%2FCurve%2FPeriodDefs.lean&view=source&end=47#L44)

### L51 Parameters.jetScale

theta Taylor 级数的变量尺度取 $\mathrm{per}=s_1\sqrt{2\pi/\sqrt d}/\Omega_0$。[Lean 源码 · 导数尺度](/?file=src%2FNew%2FCurve%2FPeriodDefs.lean&view=source&end=51#L49)
