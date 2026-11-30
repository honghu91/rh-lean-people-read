# 完整 Bessel 函数的坐标正交归一

### L10 BesselSystem.orthonormal

设 $W$ 为完整 Bessel 向量，记 $\mu$ 为幺幂商的测度。系数积 $W_i\overline{W_j}$ 可积，可将各坐标积分组成矩阵 $M=\int W(y)W(y)^*\,d\mu(y)$。幺幂作用的相位在外积中相消。对紧酉群的元素 $h$，用 Bessel 的同变性及商测度在相应共轭与左移下保持，得到 $\rho(h)M\rho(h)^*=M$。由于 $\rho$ 酉，这说明 $M$ 与全部 $\rho(h)$ 交换。 [Lean 源码 · 从同变性和商测度得到交换式](/?file=src%2FNew%2FRealPlace%2FBesselOrthonormal.lean&view=source&end=18#L8)

Bessel 系统的不可约性条件使 $M=cI$。取迹，得 $c\,\# I=\int\|W(y)\|^2\,d\mu(y)=\# I$，最后一个等号是完整函数的归一化。因为指标非空，$c=1$。取矩阵的 $(i,j)$ 项，即为 $\delta_{ij}$。 [Lean 源码 · 不可约性和迹识别常数](/?file=src%2FNew%2FRealPlace%2FBesselOrthonormal.lean&view=source&end=26#L15) · [Bessel 系统的不可约性和归一化条件](/proof/notes?file=src%2FNew%2FFilling%2FBesselSystem.lean#l85-iscutpair)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FBesselOrthonormal.lean&view=source&end=26#L10)
