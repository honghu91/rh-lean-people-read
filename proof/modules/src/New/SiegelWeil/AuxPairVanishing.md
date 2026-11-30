# 反射和把辅助下降的消失推广到任意支持数据

### L12 AuxPair.exists_atPlace_eq

给定所选各位点的局部一般线性群元。在每个分裂位点，分裂嵌入把一个群元放到该位点并确定其共轭分量。所选位点两两不共轭，所以这个嵌入在其他选定分量上为恒等。分别做这些单坐标提升再相乘，即得一个支撑在规定层位点的有限阿代尔酉元，取各局部分量恰好为给定族。 [Lean 源码 · 分裂嵌入与单坐标乘积](/?file=src%2FNew%2FSiegelWeil%2FAuxPairVanishing.lean&view=source&end=15#L12)

### L20 AuxPair.exists_annihilator_or_congr_inclMatrix

设 $x$ 是有左逆的局部域矩阵，$I_\iota$ 为指定的包含矩阵。用赋值环上的基选择，取可逆列变换 $b$，使 $P=xb$ 整且原始，因此 $P$ 有整左逆 $L$。令 $l=PL-I$，则 $lP=0$，所以 $lx=0$。 [Lean 源码 · 取原始矩阵和消去矩阵](/?file=src%2FNew%2FSiegelWeil%2FAuxPairVanishing.lean&view=source&end=27#L20)

若 $\bar l I_\iota=0$，则 $\bar P\bar L I_\iota=I_\iota$。左乘标准的行限制 $I_\iota^{\mathsf T}$，得到 $\bar L I_\iota$ 有左逆。这是方阵，故可逆，其整提升 $T=LI_\iota$ 也可逆。取 $a=bT$，便有 $xa\equiv I_\iota$，即逐项的差在极大理想内。 [Lean 源码 · 用模上的左逆得到所需列变换](/?file=src%2FNew%2FSiegelWeil%2FAuxPairVanishing.lean&view=source&end=31#L27)

[Lean 源码](/?file=src%2FNew%2FSiegelWeil%2FAuxPairVanishing.lean&view=source&end=33#L20)

### L37 AuxPair.smul_chosenGLRep_eq

设局部约化 $\tau_j$ 在包含块上的分量是 $s_j$。在选定层 $M$，条件是 $\tau_j I_\iota=I_\iota s_j$。在扭转层 $Q$，条件改成相应的转置等式，控制包含行。令 $S$ 是 $M$ 处的 $s_j$ 的第一块嵌入，且在 $Q$ 处为恒等。先将紧群元写成 $S$ 的提升与余下群元的乘积。余下约化在 $M$ 固定包含列，在 $Q$ 保持规定的抛物分块，故它按辅助层角色作用。 [Lean 源码 · 将紧群元分解出选定块](/?file=src%2FNew%2FSiegelWeil%2FAuxPairVanishing.lean&view=source&end=49#L37)

有限群作用的定义在 $M$ 的每个提升上乘了 $\psi_w(\det s_j)$，因此把原紧群作用写回该有限群作用时，要乘这些因子的逆。$Q$ 上的层角色也恰给 $\psi_w(\det s_j)^{-1}$。两者相乘即得公式。 [Lean 源码 · 层角色和有限群作用的标量](/?file=src%2FNew%2FSiegelWeil%2FAuxPairVanishing.lean&view=source&end=49#L41)

### L51 AuxPair.isAutomorphic_star_algFormCoeff

代数形式的标量矩阵系数是自守函数。复共轭保持其有理群左不变性、右局部常值性和增长条件，故共轭矩阵系数仍自守。 [Lean 源码 · 对自守矩阵系数取共轭](/?file=src%2FNew%2FSiegelWeil%2FAuxPairVanishing.lean&view=source&end=52#L51)

### L59 AuxPair.descentsVanish_of_reflectionSum

设 $y$ 被题设各选定位点的反射和消去，且扭转位点的角色均非平凡。已知共轭矩阵系数对所有 $P\otimes\Upsilon$ 的下降为零。任取在 $M,Q$ 及其共轭之外为真空的测试数据。下降是连续线性的，这类数据由无穷位多项式和有限位点陪集指示函数的张量张成。固定多项式、下降输出点和陪集尺度 $t$，用 $C_z(y)$ 表示以中心 $z$ 的陪集指示函数所得的下降值。只需证明每个 $C_z(y)=0$。 [Lean 源码 · 从一般测试数据化到陪集指示函数](/?file=src%2FNew%2FSiegelWeil%2FAuxPairVanishing.lean&view=source&end=78#L56)

**局部换陪集等式。** 对每个局部位点取整矩阵 $A_j,B_j$。若 $s_j=\overline{1+B_j^{\mathsf T}A_j}$ 可逆，则由行列式恒等式，$1+A_jB_j^{\mathsf T}$ 也可逆并给紧群元。设它满足上一条的块条件，且将 $z$ 的陪集送到 $q$ 的陪集。将各位点的这些变换同时提升到有限阿代尔群，再用 Weil 变换和下降同变性，得到

$$
C_q\!\left(\Bigl(\prod_j\psi_j(\det s_j)^{-1}\Bigr)(s_M\cdot y)\right)=C_z(y).
$$

[Lean 源码 · 局部秩更新、剩余层作用与下降同变性](/?file=src%2FNew%2FSiegelWeil%2FAuxPairVanishing.lean&view=source&end=100#L79)

**构造判断是否能化到标准支撑的消去矩阵。** 写 $Z_j$ 为陪集中心的局部矩阵。令 $D_j$ 在 $Q$ 处将非包含行乘均匀化元，其他行取恒等。对增广矩阵 $\binom{D_jZ_j}{t_j I}$ 用前面的局部引理。下块可逆给左逆。得到整消去矩阵 $l_j$ 后，用 $m_{c,j}$ 表示其第 $c$ 行在上块包含列上的剩余向量。 [Lean 源码 · 增广矩阵和这些剩余行](/?file=src%2FNew%2FSiegelWeil%2FAuxPairVanishing.lean&view=source&end=108#L101) · [局部消去矩阵](#l20-auxpairexists_annihilator_or_congr_inclmatrix)

若所有 $m_{c,j}$ 都为零，则可选局部可逆列变换 $a_j$，把增广矩阵模极大理想化成上块的包含矩阵和下块的零。约去 $D_j$ 的均匀化元后，$Z_j a_j$ 整。在 $M$ 处约化为包含矩阵，在 $Q$ 处其包含行块约化为单位。下块条件 $t_j a_j\equiv0$ 保证平移后的 $\Upsilon$ 对尺度 $t$ 的陪集常值。用上面的换陪集等式可见，对这份平移数据 $\Psi$ 的每个非零陪集，有 $\Psi(q)C_q(y)=\Psi(z)C_z(y)$。这些陪集有限且包含 $z$ 的陪集。对 $\Psi$ 的下降为零来自对 $\Upsilon$ 的原假设与平移同变性，于是这个非空有限和为零。因为 $\Psi(z)\ne0$，得 $C_z(y)=0$。 [Lean 源码 · 标准支撑、陪集分解及取和](/?file=src%2FNew%2FSiegelWeil%2FAuxPairVanishing.lean&view=source&end=139#L109)

若某个 $m_{c,j}\ne0$，消去关系 $l_j\binom{D_jZ_j}{t_jI}=0$ 允许用局部秩一更新保持同一个陪集。其包含块的约化可取任何可逆的 $s_j=I+x m_{c,j}$。若该位点属于 $M$，对这样的更新取行列式角色加权和，并在其余位点按反射和配对取和。每项换陪集等式给回同一个 $C_z(y)$，和的项数为正，因为恒等更新总可用。反射和消去 $y$，故 $C_z(y)=0$。 [Lean 源码 · 秩一更新与反射和消去](/?file=src%2FNew%2FSiegelWeil%2FAuxPairVanishing.lean&view=source&end=152#L140)

若位点属于 $Q$，取剩余域单位 $u$ 使 $\psi_j(u)\ne1$。选坐标 $b$ 使 $m_{c,j,b}\ne0$，令 $x$ 只在 $b$ 处非零，值为 $(u-1)/m_{c,j,b}$，这样 $\det(I+x m_{c,j})=u$。取其他位点恒等，换陪集等式变为 $\psi_j(u)^{-1}C_z(y)=C_z(y)$，故同样为零。所有陪集于是都给零，推出所需的一般下降消失。 [Lean 源码 · 在扭转位点选非平凡标量](/?file=src%2FNew%2FSiegelWeil%2FAuxPairVanishing.lean&view=source&end=158#L153)

[Lean 源码](/?file=src%2FNew%2FSiegelWeil%2FAuxPairVanishing.lean&view=source&end=158#L59)
