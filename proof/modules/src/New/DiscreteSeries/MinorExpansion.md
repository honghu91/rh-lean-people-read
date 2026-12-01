# 单位元附近的主子式二阶展开

下文用 Frobenius 范数。对 $\|X\|\le1/2$，矩阵对数取 $\log(1+X)=\int_0^1(1+sX)^{-1}X\,ds$。Jacobi 公式给 $\det(1+X)=\exp(\operatorname{tr}\log(1+X))$。 [矩阵对数及 Jacobi 公式](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean#l42-logoneadd "从这组定义或引理的第一条中文小节开始")

### L18 exists_det_compress_eq_exp_logOneAdd

设 $P,Q$ 为正交投影，$\|X\|\le\delta\le1/2$，$A=[P,X]$，$D=Q-P$。给定 $Y$，满足 $\operatorname{tr}([P,Q]Y)=0$、$\|A-Y\|\le\delta c$、$\|Y\|,\|D\|\le c$。由于压缩不增加范数，可对 $PX$ 使用 Jacobi 公式。取

$$
r=\int_0^1\left[
\operatorname{tr}(V PX)-\operatorname{tr}(Q W X)+\frac{s}{2}\operatorname{tr}(Y^2)
\right]ds,\quad
W=(I+sX)^{-1},\quad V=(I+sPX)^{-1}.
$$

这样两项矩阵对数的差被准确记录，得到 $\det(I+PX)=\exp(\operatorname{tr}(Q\log(I+X))-\operatorname{tr}(Y^2)/4+r)$。 [Lean 源码 · 选取误差积分并恢复行列式](/?file=src%2FNew%2FDiscreteSeries%2FMinorExpansion.lean&view=source&end=28#L15)

设 $Z=W-I$、$N=Z(AZ+A)+AZ$，故 $N+A=WAW$。用 $(I+sX)W=(I+sPX)V=I$、$P^2=P$、$Q^2=Q$ 及迹的循环性，括号内等于

$$
\begin{aligned}
&\operatorname{tr}\bigl([P,Q](A-Y+ZA-s(N+A)X)\bigr)\\
&\quad-\operatorname{tr}\bigl(sPA((N+A)(V-I)+N)\bigr)\\
&\quad-\operatorname{tr}\bigl((D-2PD)D(X+ZX)\bigr)
-\frac{s}{2}\operatorname{tr}\bigl((A-Y)(A+Y)\bigr).
\end{aligned}
$$

这里 $(P+Q-I)D=[P,Q]$，且加入的 $[P,Q]Y$ 项的迹为零。 [Lean 源码 · 用逆矩阵恒等式重排被积函数](/?file=src%2FNew%2FDiscreteSeries%2FMinorExpansion.lean&view=source&end=40#L29)

反演估计给 $\|Z\|,\|V-I\|\le2\delta$，并有 $\|A\|\le3c/2$。于是 $\|N\|\le9\delta c$、$\|N+A\|\le6c$。还可用 $\|[P,Q]\|\le2c$ 和 $\|D-2PD\|\le3c$。逐项用 $|\operatorname{tr}(MN)|\le\|M\|\|N\|$，四项分别至多 $20\delta c^2$、$32\delta c^2$、$6\delta c^2$、$2\delta c^2$。在单位区间积分，故 $|r|\le100\delta c^2$。 [Lean 源码 · 对四组误差取 Frobenius 范数界](/?file=src%2FNew%2FDiscreteSeries%2FMinorExpansion.lean&view=source&end=44#L41) · [小矩阵的反演界](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean#l33-inv_one_add_bounds)

[Lean 源码](/?file=src%2FNew%2FDiscreteSeries%2FMinorExpansion.lean&view=source&end=44#L18)

### L49 exists_principalMinor_eq_exp

设参数 $l$ 满足间距条件，$g$ 是签名酉矩阵，$X=g-I$ 且 $\epsilon=\|X\|<10^{-3}$。用 $l$ 和 $-l$ 的顺序，从 $X$ 取同号块内的严格三角掩码 $b,u$，令 $y=(I-u)g(I-b)$。掩码不增加 Frobenius 范数，展开得 $\|y-I\|\le4\epsilon$。因两次移去三角因子所需各矩阵的 Hermitian 部分均正定，Flensted–Jensen 公式给 $\psi_l(g)=\mathrm{FJ}_l(I,y)$。在由较大参数组成的坐标子空间上，两因子限制为对角线全为一的三角块，且压缩保留相应乘积。因此 $y$ 和 $g$ 的这些主子式相等，包括全空间的行列式。 [Flensted–Jensen 积分的三角移位](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FFramedCoefficient.lean#l91-flenstedjensen_shift_eq_conj) · [Lean 源码 · 三角修正与所保留的主子式](/?file=src%2FNew%2FDiscreteSeries%2FMinorExpansion.lean&view=source&end=70#L46)

现取投影 $P$ 到较小参数组成的子空间，取极大紧群元 $k$，令 $Q=kPk^*$。记 $A=[P,X]$、$B=[P,u]$、$C=[P,b]$、$T=A-B-C$。$B+C$ 正好是 $A$ 的同号对角块，$T$ 是异号块。投影与紧群都保持签名分块，因此 $\operatorname{tr}([Q,P]T)=0$，且 $\|Q-P\|=\|[P,k]\|$。将上一引理分别用于 $g$ 在 $I-P$ 的压缩、$y$ 在 $I-P$ 的压缩和 $y$ 在 $Q$ 的压缩，二阶近似矩阵依次为 $-A,-T,T$。 [Lean 源码 · 选择投影和三个近似矩阵](/?file=src%2FNew%2FDiscreteSeries%2FMinorExpansion.lean&view=source&end=90#L71)

为核对近似界，写 $m=X-u-uX$，则 $y-I=m-b-mb$。与 $P$ 取交换子并展开，$\|[P,y-I]-T\|\le7\epsilon\|A\|$，因为 $\|[P,u]\|,\|[P,b]\|\le\|A\|$ 且 $\|m\|\le(2+\epsilon)\epsilon$。换成 $Q$ 再加至多 $8\epsilon\|Q-P\|$。故三次引理可分别取 $c=\|A\|,\,4\|A\|,\,4(\|A\|+\|[P,k]\|)$。将第二、三次的指数相加再扣去第一次，用补投影主子式一致和 $\det y=\det g$，得到 $\Delta_P(k^*yk)$ 的指数

$$
\operatorname{tr}(P\log g)+\tfrac14\operatorname{tr}(A^2-2T^2)
+r_Q+r_{y,\perp}-r_{g,\perp}.
$$

[Lean 源码 · 交换子展开和三个行列式的比较](/?file=src%2FNew%2FDiscreteSeries%2FMinorExpansion.lean&view=source&end=104#L74)

令 $S$ 为签名矩阵、$V=g^{-1}-I$。酉条件和 $PS=SP$ 给 $A^*=Sg^{-1}Ag^{-1}S$。又因同号、异号块的交叉乘积迹为零，$\operatorname{tr}(A^2-2T^2)=\operatorname{tr}(A S A S)$。两式表明将二阶项换成 $\|A\|^2/4$ 的差可用 $\|V\|\le2\epsilon$ 控制，绝对值至多 $2\epsilon\|A\|^2$。把它与三次引理的误差相加，并用 $(a+b)^2\le2(a^2+b^2)$，得到

$$
\Delta_P(k^*yk)=\exp\bigl(\operatorname{tr}(P\log g)+\|A\|^2/4+r\bigr),
\quad |r|\le200000\,\epsilon(\|A\|^2+\|[P,k]\|^2).
$$

[Lean 源码 · 用签名酉条件读出二阶正项](/?file=src%2FNew%2FDiscreteSeries%2FMinorExpansion.lean&view=source&end=109#L91)

[Lean 源码](/?file=src%2FNew%2FDiscreteSeries%2FMinorExpansion.lean&view=source&end=109#L49)
