# 从框架 Gram 矩阵构造开胞腔截面

沿用框架 $F$、补框架 $F'$，末坐标投影记 $P_o$，并记 $B_o=I-P_o$。在这些列张成的空间内，实位 Hermitian 形式的矩阵为

$$
J_C=
\begin{pmatrix}-P_o&B_o\\B_o&P_o\end{pmatrix}.
$$

这里 $e_a$ 与 $e_a^*$ 成对，最后一对分别来自负定向量 $z$ 与正定向量 $x_{k_0}$。 [数学证明 · 截面在两组框架上的矩阵公式](/proof/notes?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean#l48-sectionmatrix) · [截面构造中的框架形式](#l25-gramsection)

### L17 sectionMatrix_mul_frameCols

截面的显式矩阵右乘 $F$。因为 $F^*F=I$、$(F')^*F=0$，正交补和补框架两项消失，剩下 $S=\mathrm{sectionFrame}(Z)$. [Lean 源码 · 用框架的正交性读取第一组列](/?file=src%2FNew%2FRealPlace%2FGramSection.lean&view=source&end=18#L17)

### L20 frameCols_gram_sectionMatrix

记 $Y=Y(Z,Z^*)$、$D=D(\sqrt{\delta(Z)})$，则截面在 $F$ 上的值为 $(FY+F'D)Z$。左乘 $F^*J_1$ 得 $(-P_oY+B_oD)Z$。因为 $P_oY=-P_o$、$B_oD=B_o$，括号就是 $I$，所以框架配对矩阵为 $Z$。这一计算对矩阵公式本身成立。 [Lean 源码 · 计算截面与原框架的配对](/?file=src%2FNew%2FRealPlace%2FGramSection.lean&view=source&end=21#L20)

### L25 gramSection

在开胞腔外取恒等元。在开胞腔内，需要验证显式矩阵确为酉元。记 $A=Z^{-1}$、$\xi=A_{oo}$、$s=\sqrt{1-|\xi|^2}$、$D=D(s)$、$\Delta=D(s^{-1})$，并令 $Y=Y(Z,Z^*)$、$Y'=Y(Z^*,Z)$。在由 $(F\mid F')$ 给出的正交坐标中，写

$$
X=\begin{pmatrix}A&Y'\Delta\\0&I\end{pmatrix},
\qquad
V=\begin{pmatrix}Y&A^*\Delta\\D&0\end{pmatrix}.
$$

矩阵 $X$ 可逆。直接相乘可见 $VX^{-1}$ 的第一组列是 $(Y,D)^{\mathsf T}Z$，第二组是在 $F'$ 上的截面公式。因此显式截面在这个子空间上由 $VX^{-1}$ 给出，在其正交补上为恒等。 [Lean 源码 · 把显式截面写成两个分块矩阵的商](/?file=src%2FNew%2FRealPlace%2FGramSection.lean&view=source&end=40#L25)

为验证酉性，令 $C=A^*P_o A$、$C'=AP_o A^*$。系数公式给出 $Y=-P_o-\frac12 B_o C(I+P_o)$，$Y'=-P_o-\frac12 B_o C'(I+P_o)$。又 $P_o C P_o=P_o C'P_o=|\xi|^2 P_o$。计算两个块 Gram 矩阵的共同值

$$
V^*J_CV=X^*J_C X=
\begin{pmatrix}
-C&A^*\Delta\\
\Delta A&-\Delta C'\Delta
\end{pmatrix}.
$$

其中 $V$ 的左上块为 $-P_o-(C-P_o C P_o)+s^2P_o=-C$。交叉块用 $-P_oY=-P_oY'=P_o$ 及 $D B_o=B_o$ 得到 $A^*\Delta$。$X$ 的右下块为 $-\Delta C'\Delta+(1-s^{-2}+s^{-2}|\xi|^2)P_o=-\Delta C'\Delta$。这些等式用的正是 $s^2=1-|\xi|^2$。故 $VX^{-1}$ 保持 $J_C$，而补空间上取恒等保持该处的形式，所以全截面是酉元。 [Lean 源码 · 展开两组 Gram 块并验证酉性](/?file=src%2FNew%2FRealPlace%2FGramSection.lean&view=source&end=40#L28)

### L42 measurable_gramSection

开胞腔是可测开集。在胞腔内，截面的矩阵公式实可微，因而连续。在其余区域取常值 $I$。按这两个可测集合拼接，得到矩阵值函数可测，也就得到取值于酉群的截面可测。 [数学证明 · 截面矩阵的实可微性](/proof/notes?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean#l89-differentiableat_sectionmatrix) · [Lean 源码 · 对可测的两片拼接](/?file=src%2FNew%2FRealPlace%2FGramSection.lean&view=source&end=45#L42)

### L49 diagLast_sqrt_mul_inv

开胞腔内 $s=\sqrt{\delta(Z)}>0$，因此 $D(s)D(s^{-1})$ 的所有对角项都为一。故这个积为单位阵。 [Lean 源码 · 正性允许消去末坐标的比例](/?file=src%2FNew%2FRealPlace%2FGramSection.lean&view=source&end=50#L49)

### L55 coe_gramSection

若 $Z$ 在胞腔内，按截面的分段定义选中显式矩阵这一支，所以 $\gamma_Z$ 的底层矩阵等于 $\mathrm{sectionMatrix}(Z)$。 [Lean 源码 · 读取开胞腔分支](/?file=src%2FNew%2FRealPlace%2FGramSection.lean&view=source#L55)

### L57 gramSection_eventuallyEq

若 $Z$ 在胞腔内，由开性可选整个落在胞腔内的邻域。在这邻域的每一点，$\gamma_{Z'}$ 都按显式矩阵定义。因此二者在 $Z$ 附近相等。 [Lean 源码 · 在开胞腔给出的邻域内逐点应用公式](/?file=src%2FNew%2FRealPlace%2FGramSection.lean&view=source&end=58#L57)

### L61 realFrameGram_gramSection

从上一条的点态等式，胞腔内 $\gamma_Z$ 由显式矩阵给出。该矩阵的 $F^*J_1\gamma_ZF$ 已算为 $Z$，所以截面返回原来的 Gram 矩阵。 [Lean 源码 · 把截面矩阵代入框架 Gram 等式](/?file=src%2FNew%2FRealPlace%2FGramSection.lean&view=source&end=62#L60)

### L66 exists_eq_mul_gramSection_mul

设 $Z(\gamma)=Z$ 且 $Z\in\Omega$。两组列 $(F,\gamma F)$ 与 $(F,\gamma_Z F)$ 具有同一 Gram 矩阵

$$
\begin{pmatrix}-P_o&Z\\Z^*&-P_o\end{pmatrix}.
$$

若其核中有 $(u,v)$，则 $v=Z^{-1}P_o u$、$u=(Z^*)^{-1}P_o v$。两者末坐标满足 $v_o=\xi u_o$、$u_o=\bar\xi v_o$。因为 $|\xi|<1$，两者末坐标都为零，从而 $u=v=0$。因此两组列均线性无关。由 Hermitian 形式的 Witt 扩张定理，存在酉元 $g$ 将第一组列送到第二组列。 [引用引理 · Hermitian 形式的 Witt 扩张定理](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean#l140-witt) · [Lean 源码 · 由开胞腔条件保证两组框架独立并应用 Witt 定理](/?file=src%2FNew%2FRealPlace%2FGramSection.lean&view=source&end=76#L64)

所以 $gF=F$、$g\gamma F=\gamma_Z F$，于是 $g$ 和 $g'=\gamma_Z^{-1}g\gamma$ 都固定 $F$。框架稳定子的分解将它们写在 $\mathcal U^0\mathcal H$ 中。取 $a=g^{-1}$、$b=(g')^{-1}$，就有 $\gamma=a\gamma_Z b^{-1}$，并且两边都可先写框架固定幺幂元再写正定酉元。 [引用引理 · 框架稳定子分解](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean#l223-exists_embedh_eq_of_fix_framecols) · [Lean 源码 · 分解两个框架固定元并整理等式](/?file=src%2FNew%2FRealPlace%2FGramSection.lean&view=source&end=80#L77)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FGramSection.lean&view=source&end=80#L66)
