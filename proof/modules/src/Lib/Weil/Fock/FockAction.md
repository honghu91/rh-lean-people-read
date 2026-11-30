# 实 Weil 作用与 Gaussian 余循环

记 $D$ 为符号矩阵，$P$ 为正坐标投影，$Q=I-P$，因而 $D=P-Q$。令 $T(u)=P+Qu$，$\Delta_0(u)=\overline{\det T(u)}$。 [数学证明 · Gaussian 真空和负主子式](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockVacuum.lean)

### L19 realCoordSum

设 $e:\iota_1\sqcup\iota_2\to\iota$ 是保签名的双射。将两侧坐标填入 $\iota$ 的对应位置，得到一个加法同胚，逆映射沿 $e$ 取回两组坐标。欧氏平方范数和双字符指数都等于两组坐标之和，因此 Gaussian 真空值与双字符值都等于对应两因子的积。这给出两个实 Heisenberg 数据的正交和。 [Lean 源码 · 按保签名双射拆分向量和真空](/?file=src%2FLib%2FWeil%2FFock%2FFockAction.lean&view=source&end=23#L17)

### L25 unitary_smul_eq_mulVec

符号型的酉群对列向量的作用定义为底层矩阵左乘，所以 $g\cdot x=gx$。 [Lean 源码 · 展开酉群的向量作用](/?file=src%2FLib%2FWeil%2FFock%2FFockAction.lean&view=source&end=25#L25)

### L29 realAction

由 $g^*Dg=D$，$g$ 保持 $\beta$。取行列式得 $|\det g|=1$，所以实 Jacobian 为 $|\det g|^2=1$，归一化 Lebesgue 测度也保持。$\Delta_0$ 连续且 $\Delta_0(1)=1$。由 $g^{-1}=Dg^*D$，$g^{-1}$ 的负块是 $g$ 的负块共轭转置，故 $\Delta_0(g^{-1})=\overline{\Delta_0(g)}$。 [Lean 源码 · 证明作用保持双字符与测度，并验证乘子的单位和逆元](/?file=src%2FLib%2FWeil%2FFock%2FFockAction.lean&view=source&end=31#L27)

为验证余循环，令 $k=gh$。双积分的被积函数 $e(hx)e(ky)\beta(x,y)e(x+y)$ 等于 $\exp(-z^*Az)$，其中 $z=(x,y)$，

$$
A=\begin{pmatrix}
(h^*h+I)/2 & P\\
Q & (k^*k+I)/2
\end{pmatrix}.
$$

$A+A^*=\operatorname{diag}(h^*h,k^*k)+\begin{pmatrix}I&I\\ I&I\end{pmatrix}$。第一项正定，因为 $h,k$ 可逆，第二项的二次型为 $|x+y|^2$。于是可用复 Gaussian 行列式公式，积分为 $(\det A)^{-1}$。归一化测度在两个坐标块上分解为积测度。 [数学证明 · 具有正定 Hermitian 实部的 Gaussian 积分](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean#l54-integral_gauss) · [Lean 源码 · 将双积分写成 Gaussian 并证明实部正定](/?file=src%2FLib%2FWeil%2FFock%2FFockAction.lean&view=source&end=51#L32)

令 $B=T(h)$、$F=T(k^{-1})k=Pk+Q$、$C=T(g^{-1})k=Pk+Qh$。Lean 给出的分解是

$$
A=
\begin{pmatrix}B&Q\\0&F\end{pmatrix}^{\!*}
\begin{pmatrix}P&-Q\\I&I\end{pmatrix}
\begin{pmatrix}I&I\\-B&-B+C\end{pmatrix}.
$$

右侧后两矩阵的乘积为 $\begin{pmatrix}B&P\\ I-B&F\end{pmatrix}$。再左乘第一个共轭转置矩阵，非对角块成为 $P,Q$。两个对角块为 $B^*B=P+h^*Qh$ 和 $F^*F=Q+k^*Pk$，由保持 $D=P-Q$ 的等式化为所需的两个块。中间矩阵的行列式为 $\det(P+Q)=1$。右端矩阵的第二块列减去第一块列，得到行列式 $\det C$。取整个分解的行列式并用 $|\det k|^2=1$，得到

$$
\det A
=\overline{\det T(h)}\,\overline{\det T(k^{-1})}\,\det T(g^{-1})
=\Delta_0(h)\Delta_0(k^{-1})\Delta_0(g).
$$

所以将 Gaussian 积分乘三个乘子后恰得 $1$，验证了群表示所需的平凡余循环。 [Lean 源码 · 分解 Gaussian 矩阵并识别三个乘子](/?file=src%2FLib%2FWeil%2FFock%2FFockAction.lean&view=source&end=48#L39)

[Lean 源码](/?file=src%2FLib%2FWeil%2FFock%2FFockAction.lean&view=source&end=51#L29)
