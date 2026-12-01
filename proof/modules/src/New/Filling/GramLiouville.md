# 子格的基、判别式与相对指数

用 $\widehat{\mathcal O}$ 表示整有限阿代尔，对有限伊代尔 $a$ 写 $[a]$ 为其广义指数。本节说明如何选择指定子空间上的本原格基，以及已知整列的 Gram 行列式如何限制其配对值的指数。

### L18 Filling.finAdeleMat

对于有理矩阵 $M$，将每一项沿 $E\hookrightarrow\mathbb A_{E,f}$ 嵌入，得到有限阿代尔矩阵 $M_f$。 [Lean 源码 · 逐项嵌入](/?file=src%2FNew%2FFilling%2FGramLiouville.lean&view=source&end=18#L16)

### L20 Filling.finAdeleMat_conjTranspose

域到有限阿代尔的嵌入与共轭相容，而转置只交换指标。因此 $(M^*)_f=(M_f)^*$。 [Lean 源码 · 将对角嵌入移过共轭转置](/?file=src%2FNew%2FFilling%2FGramLiouville.lean&view=source&end=20#L20)

### L22 Filling.map_conjTranspose

CM 域的复嵌入将域的共轭送到复共轭，因此对任意 $\Phi:E\hookrightarrow\mathbb C$，逐项有 $\Phi((M^*)_{ij})=\overline{\Phi(M_{ji})}$。 [Lean 源码 · 复嵌入保持共轭转置](/?file=src%2FNew%2FFilling%2FGramLiouville.lean&view=source&end=22#L22)

### L25 Filling.finAdeleMat_smul

有限位对角嵌入是环同态，故逐项保乘法。于是 $(aM)_f=a_f M_f$。 [Lean 源码 · 标量乘法的有限位像](/?file=src%2FNew%2FFilling%2FGramLiouville.lean&view=source&end=26#L24)

### L28 Filling.mul_eq_zero_of_range_le_ker

若 $Y$ 的列空间包含于 $A$ 的核，则 $AY$ 的每列都是 $A$ 作用在 $Y$ 的一列上，故各列都为零。 [Lean 源码 · 逐列应用核条件](/?file=src%2FNew%2FFilling%2FGramLiouville.lean&view=source&end=29#L28)

### L33 Filling.exists_basis_extend_ker

设 $AX$ 可逆且 $X$ 的列在子空间 $L$ 中。令 $C=(AX)^{-1}A$，则 $CX=I$。任取 $v\in L$，它唯一分解为

$$
v=X(Cv)+(v-XCv),\qquad v-XCv\in L\cap\ker A .
$$

确实 $A(v-XCv)=0$，且若 $Xb\in\ker A$，则 $AXb=0$ 迫使 $b=0$。取 $L\cap\ker A$ 的基作为列矩阵 $Y$，则 $(X,Y)$ 的列成为 $L$ 的基，且 $AY=0$。若 $P$ 是 $Y$ 的左逆，则 $(X,Y)$ 的左逆可取由 $C$ 与 $P(I-XC)$ 叠成的矩阵。 [Lean 源码 · 投影到 $X$ 的列空间并构造剩余基](/?file=src%2FNew%2FFilling%2FGramLiouville.lean&view=source&end=40#L31)

### L49 Filling.sublatticeBasis

设底域稳定不分歧，$H$ 有左逆，且 $V$ 是 $s$ 维有理子空间。取有理基矩阵 $Y$。因为 $Y_f$ 与 $H$ 都有左逆，$HY_f$ 也有左逆。阿代尔整格的原像引理给出可逆矩阵 $a$，使

$$
\{b:HY_f b\text{ 整}\}=a\widehat{\mathcal O}^{\,s},
\qquad HY_fa\text{ 本原}.
$$

于是取 $m=Y_fa$ 为所需格基。这里本原意味着列矩阵整且有整左逆。 [引用引理 · 本原化与整格原像](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean#l68-exists_preimagelattice_eq_collattice) · [Lean 源码 · 选取达到本原条件的基](/?file=src%2FNew%2FFilling%2FGramLiouville.lean&view=source&end=54#L47)

### L58 Filling.sublatticeDisc

对按上一条选取的格基 $m$，定义子格判别式 $d=\sqrt{[\det(m^*m)]}$。当在单位标准形式中使用它时，这个 Gram 矩阵是有限位判别式计算的输入。 [Lean 源码 · 从 Gram 行列式的广义指数取平方根](/?file=src%2FNew%2FFilling%2FGramLiouville.lean&view=source&end=59#L56)

### L64 Filling.sublatticeDisc_mul_index_sq_le

设 $m=Y_fa$ 为上述 $s$ 列格基，又设 $X$ 的列在 $V$ 中，$w$ 是有限位可逆矩阵。因为 $Y$ 是基，写 $X=YB$，于是 $X_fw=mA$，其中 $A=a^{-1}B_fw$。给定的修正 Gram 行列式指数 $D$ 满足

$$
D=[\det((mA)^*(mA))]=d^2[\det A]^2.
$$

由 $D\ne0$，$A$ 的行列式是伊代尔，且 $d>0$。 [引用引理 · 共轭换基的 Gram 行列式指数](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean#l49-genindex_det_conj) · [Lean 源码 · 重写为同一格基乘系数矩阵](/?file=src%2FNew%2FFilling%2FGramLiouville.lean&view=source&end=75#L64)

整性假设给 $HmA$ 整。左乘 $Hm$ 的整左逆得 $A$ 整，所以 $[\widehat{\mathcal O}^{\,s}:A\widehat{\mathcal O}^{\,s}]=[\det A]$。设 $W$ 为 $Y_0 Hm$ 的整列格，其中 $Y_0$ 是题设用于取值的矩阵。由于 $Y_0 HmA$ 的列都在子模 $K$ 中，由 $Y_0 Hm$ 诱导的满射 $\widehat{\mathcal O}^{\,s}\to W/(K\cap W)$ 消去 $A\widehat{\mathcal O}^{\,s}$，因此经过模它的商。故 $i=[W:K\cap W]$ 有限，且 $1\le i\le[\det A]$。代回 Gram 指数等式得 $(di)^2\le D$。 [整列格的指数等于行列式指数](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FGeneralisedIndex.lean#l38-submoduleindex_collattice_intvectors) · [Lean 源码 · 用列格指数控制目标相对指数](/?file=src%2FNew%2FFilling%2FGramLiouville.lean&view=source&end=79#L74)

[Lean 源码](/?file=src%2FNew%2FFilling%2FGramLiouville.lean&view=source&end=79#L64)
