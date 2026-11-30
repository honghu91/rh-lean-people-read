# 曲线周期及 theta 导数的归一化尺度

### L13 Parameters.vacuumRoot

令 $f$ 为 $E$ 的无穷位数。取有限真空乘子 $\chi_{\rm fin}(\alpha)$ 的逆的主 $f$ 次根，记为 $s_0$。[Lean 源码 · 用复主幂定义](/?file=src%2FNew%2FCurve%2FPeriodDefs.lean&view=source&end=13#L11)

### L19 Parameters.norm_gal_vacuumRoot

有限真空乘子的某个正整数次幂可写成落在 $K$ 的范数表达，故固定 $K$ 的 $\sigma$ 保持这一幂的模。于是 $|\sigma(s_0)|=|s_0|$。乘子的角色部分模一，剩余部分由 $\alpha$ 的 idèle 绝对值给出。利用相对微分理想生成元将 $\alpha\bar\alpha$ 的有限局部范数相乘，并用根判别式的乘积公式，得到

$$
|\sigma(s_0)|^2=\frac{\operatorname{rd}(E)}{\sqrt d}.
$$

比较同一次正整数幂即可约去乘子的辅助幂。[Lean 源码 · 固定幂与相对微分理想的计算](/?file=src%2FNew%2FCurve%2FPeriodDefs.lean&view=source&end=30#L17)

### L33 Parameters.cmCurve

在虚二次域 $K=\mathbb Q(\sqrt{-d})$ 上，选择格为整数环的一个复数倍的 CM 曲线数据。[Lean 源码 · 选择 CM 格模型](/?file=src%2FNew%2FCurve%2FPeriodDefs.lean&view=source&end=34#L32)

### L37 Parameters.Ω₀

沿用 L33 的选择，取格 $\Omega_0\mathcal O_K$ 中的非零缩放周期 $\Omega_0$。[Lean 源码 · 从同一存在定理取周期](/?file=src%2FNew%2FCurve%2FPeriodDefs.lean&view=source&end=38#L36)

### L41 Parameters.areaScale

取正平方根 $\sqrt{2\pi/\sqrt d}$，因其非零，将其作为复数单位使用。[Lean 源码 · 正面积尺度](/?file=src%2FNew%2FCurve%2FPeriodDefs.lean&view=source&end=42#L40)

### L46 Parameters.periodFactor

以 CM 曲线的 Chowla–Selberg 归一化常数除真空根 $s_0$，所得比例记为 $s_1$。[Lean 源码 · 周期因子](/?file=src%2FNew%2FCurve%2FPeriodDefs.lean&view=source&end=47#L44)

### L51 Parameters.jetScale

theta Taylor 级数的变量尺度取 $\mathrm{per}=s_1\sqrt{2\pi/\sqrt d}/\Omega_0$。[Lean 源码 · 导数尺度](/?file=src%2FNew%2FCurve%2FPeriodDefs.lean&view=source&end=51#L49)
