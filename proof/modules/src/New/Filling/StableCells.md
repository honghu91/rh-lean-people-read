# 大胞分块、链接子空间与幺幂不变性

写 $V=A\oplus W\oplus A^*$，其中 $A=\langle e_a\rangle$ 与 $A^*=\langle e_a^*\rangle$ 对偶且各向同性，$W=X_0\oplus Ez$ 为中间非退化块。以下用下标 $W$ 表示取中间坐标，$v_-$ 表示取 $A^*$ 的坐标。矩阵 $\gamma$ 保持整个 Hermitian 形式。 [框架对和链接子空间的定义](/proof/notes?file=src%2FNew%2FFilling%2FEichlerFlag.lean#l52-framepair "从这组定义或引理的第一条中文小节开始")

格基、框架对和链接的定义集中在 Eichler 格的构造。 [数学定义 · 从各向同性框架对构造链接](/proof/notes?file=src%2FNew%2FFilling%2FEichlerFlag.lean#l63-link)

## 链接的坐标描述

### L15 splitGram_mulVec

设 $J_W$ 是 $W$ 的 Gram 矩阵。按双曲对偶坐标排列，整个 Gram 矩阵的两个外侧块交换 $A$、$A^*$ 的坐标，中央只作用 $J_W$。故对 $v=(v_+,v_W,v_-)$，有 $Jv=(v_-,J_Wv_W,v_+)$。 [Lean 源码 · 展开分块矩阵乘法](/?file=src%2FNew%2FFilling%2FStableCells.lean&view=source&end=16#L15)

### L18 linkMatrix_mulVec

链接矩阵上半块取 $v$ 的中间坐标，下半块先作用 $\gamma^{-1}$ 再取中间坐标。故其对 $v$ 的作用为 $(v_W,(\gamma^{-1}v)_W)$。 [Lean 源码 · 链接矩阵的两个投影](/?file=src%2FNew%2FFilling%2FStableCells.lean&view=source&end=19#L18)

### L21 isotropicFramePair_mulVec_eq_zero_iff

框架对由 $e_a$ 和 $\gamma e_a$ 的列组成。其共轭转置乘 $J$ 再作用于 $v$，所得坐标是 $\langle e_a,v\rangle$ 和 $\langle\gamma e_a,v\rangle$。第一组是 $v_-$，而按酉性第二组是 $\langle e_a,\gamma^{-1}v\rangle$，即 $(\gamma^{-1}v)_-$。因此属于该核当且仅当两组外侧坐标都为零。 [Lean 源码 · 用酉性将配对移到 $\gamma^{-1}v$](/?file=src%2FNew%2FFilling%2FStableCells.lean&view=source&end=24#L21)

### L28 mem_link

结合核条件与链接矩阵的作用，$(p_L,p_R)\in\mathrm{link}(\gamma)$ 当且仅当有向量 $v$，使 $v=(a',p_L,0)$、$\gamma^{-1}v=(a,p_R,0)$。等价地，有 $a$ 使得 $\gamma(a,p_R,0)$ 的中间和末块为 $(p_L,0)$。 [Lean 源码 · 用 $\gamma^{-1}v$ 重写存在条件](/?file=src%2FNew%2FFilling%2FStableCells.lean&view=source&end=32#L28)

## 保持框架与判别量

### L34 IsNormalForm.inv

设 $\gamma$ 满足正规形条件，共用系数 $c$ 满足 $c\bar c=1$。每个 $a\ge j$ 都有见证 $F x=\gamma F y$，其中 $x_a=c$、$y_a=1$，两向量的更高坐标均为零。作用 $\gamma^{-1}$ 并乘 $\bar c$，得 [正规形的共用系数和共同框架向量](/proof/notes?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean#l61-isnormalform)

$$
F(\bar c y)=\gamma^{-1}F(\bar c x).
$$

两侧在 $a$ 处的系数变为 $\bar c$ 和 $1$，更高坐标仍为零，故 $\gamma^{-1}$ 以 $\bar c$ 满足正规形条件。 [Lean 源码 · 交换两套坐标并乘共轭单位](/?file=src%2FNew%2FFilling%2FStableCells.lean&view=source&end=36#L34)

### L38 Filling.exists_frameImage_eq_of_isNormalForm

给定系数向量 $y$，从最高框架指标往下调整 $\gamma F$ 一侧的系数。开始时更高坐标的条件为空，两侧都取零向量。设已有 $F x=\gamma F y'$，且严格高于 $a$ 的坐标与 $y$ 相同。取正规形见证 $F x^{(a)}=\gamma F z^{(a)}$，其中 $z^{(a)}$ 在 $a$ 处为 $1$、更高坐标为零。给等式两侧对应加上 $(y(a)-y'(a))x^{(a)}$、$(y(a)-y'(a))z^{(a)}$ 的框架像，保留等式和更高坐标，同时将 $y'$ 的第 $a$ 项改为 $y(a)$。降到 $j$ 即得到所需两向量。 [Lean 源码 · 在框架指标上作逆向归纳](/?file=src%2FNew%2FFilling%2FStableCells.lean&view=source&end=44#L38)

### L46 IsNormalForm.besselU_mul

幺幂元 $u$ 作用于框架时满足 $uF=F M_u$，其中 $M_u$ 为上单位三角矩阵。若 $F x=\gamma F y$ 给出第 $a$ 个正规形见证，则 $F(M_u x)=u\gamma F y$。由于 $x$ 的高于 $a$ 的坐标为零，$M_u x$ 的高坐标也全为零，且第 $a$ 项保持 $x_a$。所以原来的常数 $c$ 仍可用于 $u\gamma$。 [引用引理 · 框架上的上单位三角矩阵](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean#l159-framematrix_unitriangular) · [Lean 源码 · 用幺幂矩阵更新正规形见证](/?file=src%2FNew%2FFilling%2FStableCells.lean&view=source&end=49#L46)

### L51 Filling.link_besselU_mul

取 $(p_L,p_R)\in\mathrm{link}(\gamma)$，用 $v=(a',p_L,0)$、$\gamma^{-1}v=(a,p_R,0)$ 作见证。设 $\tau=u^{-1}\gamma u'$。则 $u^{-1}v$ 与 $\tau^{-1}u^{-1}v=(u')^{-1}\gamma^{-1}v$ 的末块仍为零，中间块仍为 $p_L,p_R$。这是因为幺幂矩阵在末块为零时保持中间坐标。故原链接包含于 $\mathrm{link}(\tau)$。将过程用于 $u^{-1},(u')^{-1}$ 得反向包含。 [Lean 源码 · 用幺幂矩阵传递两边的链接见证](/?file=src%2FNew%2FFilling%2FStableCells.lean&view=source&end=55#L51)

### L57 Filling.frameDisc_frameGram_besselU_mul

判别量由整个框架行列式和紧前一个前导子式组成。两侧乘幺幂元时，所有前导子式保持不变，故这两个行列式及它们组合成的判别量保持不变。 [引用引理 · 前导子式的幺幂不变性](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FEichlerMaps.lean#l34-fillingleadingminor_framegram_besselu_mul) · [Lean 源码 · 对两个前导子式应用不变性](/?file=src%2FNew%2FFilling%2FStableCells.lean&view=source&end=60#L57)

### L64 Filling.isStable_hasLevel

第 $j$ 层条件要求正规形、阶数 $j$ 的前导子式非零，以及判别量非零恰当 $j>o$。左乘幺幂元保持正规形。由于取逆也保持正规形，对逆元左乘再取逆，说明右乘幺幂元同样保持正规形。前导子式与判别量在两侧幺幂作用下都不变。因此 $u^{-1}\gamma u'$ 属于第 $j$ 层恰当 $\gamma$ 属于该层，反向用逆幺幂元。 [填充论证中的层条件](/proof/notes?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean#l92-fillinghaslevel) · [Lean 源码 · 同时传递正规形、前导子式和判别量](/?file=src%2FNew%2FFilling%2FStableCells.lean&view=source&end=67#L64)

## 链接的正交性与大胞的中间块

### L71 mem_link_iff_orthogonal

现在在填充数据的 CM 域上工作，$J$ 是非退化的。在 $V\oplus V$ 上取 $J\oplus(-J)$，令 $L_\gamma=\{(\gamma v,v):v\in V\}$。酉性给 $\langle\gamma v,\gamma w\rangle-\langle v,w\rangle=0$，故 $L_\gamma$ 全各向同性。其维数为 $\dim V$，是总维数的一半，于是 $L_\gamma^\perp=L_\gamma$。令 $I=A\oplus A$，则 $I^\perp=A^\perp\oplus A^\perp$，而 $I^\perp/I$ 与带 $J_W\oplus(-J_W)$ 的 $W\oplus W$ 同构。由坐标描述，$\mathrm{link}(\gamma)$ 是 $L_\gamma\cap I^\perp$ 在该商中的像，因而也是全各向同性的。 [链接的坐标描述](/proof/notes?file=src%2FNew%2FFilling%2FStableCells.lean#l28-mem_link) · [Lean 源码 · 用酉等式证明链接中的向量彼此正交](/?file=src%2FNew%2FFilling%2FStableCells.lean&view=source&end=74#L69)

若 $p$ 与链接中每个向量正交，取它的提升 $\tilde p\in I^\perp$。那么 $\tilde p$ 与 $L_\gamma\cap I^\perp$ 正交。有限维非退化空间中有

$$
(L_\gamma\cap I^\perp)^\perp=L_\gamma^\perp+(I^\perp)^\perp=L_\gamma+I .
$$

因此 $\tilde p=\ell+i$，其中 $\ell\in L_\gamma$、$i\in I$。由于 $\tilde p,i\in I^\perp$，也有 $\ell\in I^\perp$。这样 $p$ 来自 $L_\gamma\cap I^\perp$，即属于链接。Lean 中的等价表述是同时指定两个中间投影，再用湮灭子条件解出共同提升。 [由湮灭子条件解联立线性方程](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean#l37-exists_mulvec_eq_of_annihilator) · [Lean 源码 · 由正交条件求得两个投影的共同提升](/?file=src%2FNew%2FFilling%2FStableCells.lean&view=source&end=79#L75)

[Lean 源码](/?file=src%2FNew%2FFilling%2FStableCells.lean&view=source&end=79#L71)

### L87 Filling.frameDisc_weylElem_mul

若 $\sigma$ 固定双曲对，$w_p\sigma$ 的框架乘积矩阵为 $\operatorname{diag}(p_0,\ldots,p_{o-1},t)$，其中 $t=\langle z,\sigma z\rangle$。设 $d=\prod_{a<o}p_a$，则最后两个前导子式分别为 $d$ 和 $dt$。代入判别量的定义，得

$$
(dt)\overline{(dt)}-N^2d\bar d=d\bar d(t\bar t-N^2).
$$

[引用引理 · 大胞框架乘积矩阵为对角矩阵](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean#l541-fillingframegram_weylelem_mul) · [Lean 源码 · 代入两个对角行列式](/?file=src%2FNew%2FFilling%2FStableCells.lean&view=source&end=91#L84)

### L96 Filling.link_big_cell_eq_iff

将 $\gamma=w_p\sigma$ 代入链接的坐标描述。$\sigma$ 固定双曲对并保持 $W$，而 $w_p$ 将 $A$ 的第 $a$ 个坐标乘单位 $p_a$ 送到 $A^*$，并固定 $W$。因此 $\gamma(a,p_R,0)$ 的末块为 $\operatorname{diag}(p_a)a$，中间块为 $\sigma p_R$。末块为零迫使 $a=0$，只剩条件 $p_L=\sigma p_R$。所以链接是 $\sigma|_W$ 的图像。两个这样的图像相同恰当中间作用相同；两者在双曲对上都已取恒等，故等价于 $\sigma=\tau$。 [Lean 源码 · 消去 Weyl 参数并辨认中间块](/?file=src%2FNew%2FFilling%2FStableCells.lean&view=source&end=100#L93)
