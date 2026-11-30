# 好形式之间转移 Hecke 迹、行列式和维数

行空间来自 $Y_0$，每个单次提升则从 $W_j$ 上的好形式出发。下面的比较让同一个 Hecke 算子可以先在 $W_j$ 上由 Rallis 内积公式识别，再把其行列式用到行空间。[好幂等元和行空间](/proof/notes?file=src%2FNew%2FTrace%2FGoodIdempotent.lean#l115-datagoodforms) · [行空间的体积估计](/proof/grh#体积比与共体积下界)

### L27 Data.exists_common_hecke_rallis

设 $V,V'$ 都满足无穷位的间隙条件，因而主同余层固定的形式空间有限维。假设同一族 Rallis 项分别以系数 $a,a'$ 加权，在两空间上对所有向量对收敛到 $B,B'$。要构造同一个 $p$，使 $B(z,y)=a\langle z,p_Vy\rangle$ 且 $B'(z,y)=a'\langle z,p_{V'}y\rangle$。

固定一项，取其有限阿代尔陪集代表 $r$。记 $K$ 为主层，$H=K\cap rKr^{-1}$。$K$ 紧，$H$ 开，所以 $K/H$ 有限。若 $y$ 被 $K$ 固定，则 $r y$ 被 $H$ 固定，故 $K$ 对 $r y$ 的投影可以用 $K/H$ 的代表 $q$ 平均。且 $q^{-1}y=y$，所以各项等于 $(qrq^{-1})y$。这些共轭在选定的层位点仍为单位，故相应群代数和属于共用的 Hecke 代数。乘以该 Rallis 项的真空系数及残数矩阵数的倒数，得到同一个 Hecke 元素，在两空间上分别实现对应的矩阵系数。[Lean 源码 · 陪集平均并构造同一个元素](/?file=src%2FNew%2FTrace%2FGoodFormTransfer.lean&view=source&end=47#L35)

将共用 Hecke 代数同时送入两主层空间的线性算子，再送到乘过 $a,a'$ 的矩阵系数对。这个像是有限维线性空间，因而在逐点收敛的函数空间中闭。每个成对的 Rallis 项都在像中，部分和也在像中，故极限 $(B,B')$ 在像中。取其原像便得到 $p$。[Lean 源码 · 用有限维闭像取极限](/?file=src%2FNew%2FTrace%2FGoodFormTransfer.lean&view=source&end=35#L22)

[Lean 源码](/?file=src%2FNew%2FTrace%2FGoodFormTransfer.lean&view=source&end=47#L27)

### L56 Data.trace_heckeOnGood_eq

设 $V,V'$ 的类型满足刚性条件，即在指定的 Hecke 特征系统 $q$ 与层位点 $w$ 上，各自至多出现一个本原标签。主层空间有限维，只有有限多个非零同时特征空间。取两空间上出现的系统的并集 $F$，用 Hecke 元素 $\pi_q$ 同时投影到每个 $q$ 分量。在好形式上计算 $p$ 的迹，等同在整个主层空间计算 $p$ 乘以好幂等投影的迹，再按 $p\pi_q$ 求和。[原始类型的刚性](/proof/notes?file=src%2FNew%2FTrace%2FLabelRigidity.lean) · [Lean 源码 · 投影、限制与迹](/?file=src%2FNew%2FTrace%2FGoodFormTransfer.lean&view=source&end=74#L56)

对每个好标签族 $c$ 及各个 $w$，使用三次扭转引理选取 $Q_{q,w}(c_w)$。其局部幂等元在特征多项式可约的矩阵上与原幂等元有同一系数。若 $c_w$ 本原，则 $Q_{q,w}(c_w)$ 仍本原，且避开 $V,V'$ 在该 $(q,w)$ 可能出现的两个标签。好标签族至少有一个本原分量，所以修改后的张量幂等元在两空间的 $q$ 分量均作用为零。于是，对两边计算迹都可把原来的好幂等元 $e_0$ 换成

$$
e_0-\sum_{c\ {\rm good}}\bigotimes_w e_{Q_{q,w}(c_w)}.
$$

差的系数在所有局部特征多项式均可约时为零，因为每个局部因子的系数都保持。因此每个系数非零的族 $g$ 至少在一个位点有不可约的剩余特征多项式。[三次扭转引理](/proof/notes?file=src%2FNew%2FTrace%2FBadShare.lean#l64-exists_labelidem_eq_off_irreducible) · [Lean 源码 · 使修改项消失并识别支撑](/?file=src%2FNew%2FTrace%2FGoodFormTransfer.lean&view=source&end=78#L59)

展开 $p\pi_q$ 的 Hecke 群代数表达式后，每项的迹来自一个层陪集。对上述位点，有限域矩阵 $g_w$ 是该陪集各元素的整局部约化。特征多项式可与约化交换，所以它们的首一特征多项式在剩余域不可约，从而在局部域不可约。由此满足简单迹公式的支撑条件。数据的域次数、间隙和尖型核阶数也满足该公式的阈值，故这项迹在 $V,V'$ 上相同。对所有群代数系数和 $q$ 求和，得到同一 $p$ 在两边的迹相等。[简单迹公式的比较定理](/proof/notes?file=src%2FLib%2FLocalGL%2FTraceFormula%2FTraceComparison.lean#l195-spaceexists_trace_eq) · [Lean 源码 · 检查局部不可约性和阈值](/?file=src%2FNew%2FTrace%2FGoodFormTransfer.lean&view=source&end=91#L75)

[Lean 源码](/?file=src%2FNew%2FTrace%2FGoodFormTransfer.lean&view=source&end=89#L56)

### L94 Data.det_heckeOnGood_eq

先对 Hecke 单位应用 L56，得到两个好形式空间维数相等。记 $p$ 的两侧算子为 $A,A'$。对每个正整数 $j$，Hecke 作用保乘法，因此 L56 应用于 $p^j$ 给出 $\operatorname{tr}(A^j)=\operatorname{tr}((A')^j)$。同一维数和这些幂迹确定特征多项式，可用 Newton 恒等式逐次求其系数。取常数项即得 $\det A=\det A'$。[Lean 源码 · 由幂迹比较特征多项式](/?file=src%2FNew%2FTrace%2FGoodFormTransfer.lean&view=source&end=98#L93)

### L103 Data.goodForms_inf_eigenPart_eq_bot

设 $V'$ 的好形式与 $q$ 特征空间的交为零。用共用 Hecke 元素 $\pi$ 选出 $q$ 分量，同时令它在 $V'$ 的其他非零特征分量上为零。它保持好形式，而其作用的像落在与 $q$ 分量的交，所以它在 $V'$ 的好形式上为零。于是 $1-\pi$ 在该处为恒等，行列式为 $1$。由 L94，$1-\pi$ 在 $V$ 的好形式上也有行列式 $1$，故核为零。任何属于 $V$ 的好形式和 $q$ 分量之交的向量都被 $1-\pi$ 消去，所以该交为零。[Lean 源码 · 用行列式推出交空间消失](/?file=src%2FNew%2FTrace%2FGoodFormTransfer.lean&view=source&end=110#L100)

### L116 Data.finrank_rows_eq_finrank_goodForms

在 L56 取 Hecke 单位。$Y_0$ 与 $W_j$ 具有所需的刚性标签和参数间隙，故单位算子的迹相同。两侧的迹就是各自好形式的复维数。由行空间的定义，得到 $\dim_{\mathbb C}\mathrm{rows}=\dim_{\mathbb C}\mathrm{goodForms}(W_j)$。[Lean 源码 · 对单位取迹](/?file=src%2FNew%2FTrace%2FGoodFormTransfer.lean&view=source&end=118#L113)
