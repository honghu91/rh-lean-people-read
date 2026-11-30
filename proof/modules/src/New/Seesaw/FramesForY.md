# 分次格的幺模性与无穷位框架

在分次编号下，Gram 矩阵在非串部分为单位阵。串中的反序配对给出双曲块，若串长为奇数，中央坐标的值为 $-N$。[分次 Gram 矩阵](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FDegreeAndUnipotent.lean#l22-gradedgram)

### L15 isUnimodular_gradedLatticeBasis_gram

设 $\pi\bar\pi$ 等于 $N$ 在系数环中的像，且 $u\bar u=1$。当串长为偶数时，每对串坐标的缩放是 $ua^{-1}$ 和 $u\bar a$。第一项的共轭乘以第二项为 $1$，所以双曲块保持 $\begin{pmatrix}0&1\\1&0\end{pmatrix}$。非串部分也保持单位阵。

当串长为奇数时，非中央的双曲对两侧均乘 $u$，Gram 条目仍不变。设 $e$ 为非串部分的最后一行，$z$ 为串的中央向量。用新基 $e'=\bar\pi^{-1}e+u(\pi\bar\pi)^{-1}z$、$z'=uz$。原两向量正交且平方分别为 $1,-N$，因此新 Gram 块和它的逆为

$$
 \begin{pmatrix}0&-1\\-1&-N\end{pmatrix},
 \qquad
 \begin{pmatrix}N&-1\\-1&0\end{pmatrix}.
$$

其中左上项为零来自 $1/(\pi\bar\pi)-N/(\pi\bar\pi)^2=0$。两个矩阵逐项整数，其余双曲块与单位块也都有整数逆。因此换基后的整体 Gram 矩阵 Hermitian 且在任意指定整子环中可逆。[分次格基](/proof/notes?file=src%2FNew%2FSeesaw%2FLatticeAndTorsionDefs.lean#l16-gradedlatticebasis) · [Lean 源码 · 逐块求 Gram 矩阵及其逆](/?file=src%2FNew%2FSeesaw%2FFramesForY.lean&view=source&end=24#L15)

### L29 exists_frame_gradedGram

设 $N>0$。对每个双曲对 $(z_b,z_{b^{\mathrm{rev}}})$ 取和、差向量，并分别除以 $\sqrt2$。两向量在给定 Gram 型下互相正交，平方分别为 $1,-1$。奇数串的中央向量除以 $\sqrt N$，平方成为 $-1$。保留其他单位向量，负向量总数便是 $\lfloor(s+1)/2\rfloor$。给定符号族也有同样的负向数，所以分别重编号正、负向量得到所需框架。若 $N=1$，双曲换基和中央缩放在标准复内积下也都是酉的，重编号保持此性质，故 $y^*y=I$。[Lean 源码 · 构造与正交性](/?file=src%2FNew%2FSeesaw%2FFramesForY.lean&view=source&end=36#L26)
