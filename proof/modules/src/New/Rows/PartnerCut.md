# 用列条件截取稳定子

### L16 FixesColsOff

设 $E=\operatorname{inc}(e)$ 是指标嵌入矩阵。$1-EE^{\mathsf T}$ 投影到补坐标。等式 $z(1-EE^{\mathsf T})=1-EE^{\mathsf T}$ 等价于 $z$ 在补坐标上的各列和单位矩阵相同。[Lean 源码 · 列条件](/?file=src%2FNew%2FRows%2FPartnerCut.lean&view=source&end=17#L15)

### L21 rowStabilizer

在 $\mathrm{GL}_N(R)$ 中，取 L16 的列稳定子与 $w$ 在经 $\varphi:R\to S$ 约化后右乘作用的稳定子之交。这就是满足补列条件及 $w\varphi(A)=w$ 的子群 $H$。[Lean 源码 · 两稳定子的交](/?file=src%2FNew%2FRows%2FPartnerCut.lean&view=source&end=23#L19)

### L27 columnDatum

对 $N\times r$ 矩阵 $\sigma$，若 $w\varphi(\sigma)=wE$，取 $e$ 指定的 $r$ 行所成方阵的行列式并施以 $\chi$。其他矩阵的数据值为零。[Lean 源码 · 函数定义](/?file=src%2FNew%2FRows%2FPartnerCut.lean&view=source&end=28#L25)

### L33 columnDatum_mul_ite_eq

设 $F$ 在 $H$ 的左乘下不变。若 $z$ 满足补列条件，则 $z=1+(z-1)EE^{\mathsf T}$。用 $E^{\mathsf T}E=I$ 可从该式读出，L27 的支撑等式等价于 $w\varphi(z)=w$。由 $\det(I+AB)=\det(I+BA)$，$z$ 的行列式是其 $e$ 行列方块的行列式。若 $z$ 不可逆，则其行列式不是单位，故 $\chi(\det z)=0$。若 $z$ 可逆，则支撑条件和补列条件合起来恰是 $z\in H$，在这里 $F(z^{-1}y)=F(y)$。因此列数据乘补列指示函数和 $F(y)$，等于 $\mathbf1_H(z)\chi(\det z)F(z^{-1}y)$，右边只在 $z\in H$ 时求值。[Lean 源码 · 改写成块行列式并按可逆性讨论](/?file=src%2FNew%2FRows%2FPartnerCut.lean&view=source&end=43#L30)
