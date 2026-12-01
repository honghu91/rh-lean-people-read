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

设 $Q$ 各处角色非平凡，且对每个在某个 $M$ 位点有非零行的行族，相应反射和的张量作用消去 $y$。假设共轭矩阵系数对每个 $P\otimes\Upsilon$ 的下降为零。下降是连续线性的。有限与无穷的张成引理把在 $M,Q$ 及其共轭之外为真空的测试数据归约为多项式与局部陪集指示函数的组合。固定多项式、输出点与尺度 $t$，用 $C_z(y)$ 记以 $z$ 为中心的陪集指示函数所得的下降值。因输入为共轭矩阵系数，此值对 $y$ 共轭线性。只需逐个证明 $C_z(y)=0$。 [带真空限制的张成引理](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l182-spaceext_integrated) · [Lean 源码 · 从一般测试数据化到陪集指示函数](/?file=src%2FNew%2FSiegelWeil%2FAuxPairVanishing.lean&view=source&end=78#L56)

**局部换陪集等式。** 对每个局部位点取整矩阵 $A_j,B_j$。若 $s_j=\overline{1+B_j^{\mathsf T}A_j}$ 可逆，则由行列式恒等式，$1+A_jB_j^{\mathsf T}$ 也可逆并给紧群元。设它满足上一条的块条件，且将 $z$ 的陪集送到 $q$ 的陪集。将各位点的这些变换同时提升到有限阿代尔群，再用 Weil 变换和下降同变性，得到

$$
C_q\!\left(\Bigl(\prod_j\psi_j(\det s_j)^{-1}\Bigr)(s_M\cdot y)\right)=C_z(y).
$$

[Lean 源码 · 局部秩更新、剩余层作用与下降同变性](/?file=src%2FNew%2FSiegelWeil%2FAuxPairVanishing.lean&view=source&end=100#L79)

**构造判断是否能化到标准支撑的消去矩阵。** 写 $Z_j$ 为陪集中心的局部矩阵。令 $D_j$ 在 $Q$ 处将非包含行乘均匀化元，其他行取恒等。对增广矩阵 $\binom{D_jZ_j}{t_j I}$ 用前面的局部引理。下块可逆给左逆。得到整消去矩阵 $l_j$ 后，用 $m_{c,j}$ 表示其第 $c$ 行在上块包含列上的剩余向量。 [Lean 源码 · 增广矩阵和这些剩余行](/?file=src%2FNew%2FSiegelWeil%2FAuxPairVanishing.lean&view=source&end=108#L101) · [局部消去矩阵](#l20-auxpairexists_annihilator_or_congr_inclmatrix)

若全部 $m_{c,j}=0$，取 $a_j$ 使增广矩阵的上块约化为包含矩阵、下块约化为零。对 $Q$ 的非包含行，用乘均匀化元后属于极大理想推出 $Z_j a_j$ 整。其 $M$ 约化是包含矩阵、$Q$ 的包含行约化为单位。又 $t_j a_j\equiv0$，故右乘所提升的 $A$ 后，$\Upsilon$ 的有限函数 $\Psi$ 在尺度 $t$ 的陪集上常值，且 $\Psi(z)\ne0$。

对任一 $\Psi(q)\ne0$ 的陪集，令 $Y_j=q_j a_j$，用更新 $1+(Y_j-I_\iota)I_\iota^{\mathsf T}$ 将参考中心 $I_\iota A^{-1}$ 送到 $q$。其包含块在 $M$ 是单位，在 $Q$ 的行列式权之积就是 $\Psi(q)$。换陪集等式的输入标量取逆，而 $C_q$ 对 $y$ 共轭线性，于是 $\Psi(q)C_q(y)$ 等于参考中心的下降值，也就等于 $\Psi(z)C_z(y)$。这些非零陪集有限且包含 $z$。对 $\Psi$ 的下降由对 $\Upsilon$ 的假设及平移同变性为零，所以等值项之和为零。由 $\Psi(z)\ne0$ 得 $C_z(y)=0$。 [Lean 源码 · 标准支撑、陪集分解及取和](/?file=src%2FNew%2FSiegelWeil%2FAuxPairVanishing.lean&view=source&end=139#L109)

若某个 $m_{c,j}\ne0$，取该行 $c$。将 $l_j$ 的此行分成上块 $u_j$ 和下块 $v_j$，则 $u_jD_jZ_j=-t_jv_j$。提升任意剩余列 $x$ 为整列 $\tilde x$，用 $1+I_\iota\tilde x\,u_jD_j$ 更新。中心改变为 $Z_j-t_j I_\iota\tilde x\,v_j$，仍在原陪集，包含块约化为 $s_j=I+x m_{c,j}$。在 $M$ 处，更新的像落入包含行，在 $Q$ 处，$D_j$ 使非包含列的更新在约化后为零。这给出换陪集等式所需的两种块条件。

若非零行出现在 $M$，在 $M$ 的各因子对所有可逆的这类更新取反射和，令 $Q$ 的更新为恒等。按行列式角色加权的每项送入换陪集等式，都给同一 $C_z(y)$。项数为正，因为恒等更新可取。张量反射和消去 $y$，所以此项数乘 $C_z(y)$ 为零，进而 $C_z(y)=0$。 [Lean 源码 · 秩一更新与反射和消去](/?file=src%2FNew%2FSiegelWeil%2FAuxPairVanishing.lean&view=source&end=152#L140)

若该位点在 $Q$，取剩余域单位 $u$ 使 $\psi_j(u)\ne1$。取 $b$ 使 $m_{c,j,b}\ne0$，令 $x$ 只在坐标 $b$ 取 $(u-1)/m_{c,j,b}$，于是 $\det(I+x m_{c,j})=u$。其他位点取恒等。换陪集等式的输入乘以 $\psi_j(u)^{-1}$，经共轭线性得到 $\psi_j(u)C_z(y)=C_z(y)$，故 $C_z(y)=0$。所有陪集均为零，即得一般下降消失。 [Lean 源码 · 在扭转位点选非平凡标量](/?file=src%2FNew%2FSiegelWeil%2FAuxPairVanishing.lean&view=source&end=158#L153)

[Lean 源码](/?file=src%2FNew%2FSiegelWeil%2FAuxPairVanishing.lean&view=source&end=158#L59)
