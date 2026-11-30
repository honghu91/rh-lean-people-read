# 层素数的 Fourier 变换与标记 Hecke 算子的指数

## 层素数 $N$ 处的估计

### L31 Data.norm_detCharAt_diagN_le

设 $i\le2m$。在分裂位点集的一部分取最后对角元为 $N$，其余取 $1$。行列式特征标的局部绝对值修正随秩参数递减，因而可以先以上界所对应的参数零估计。接着用自守特征标的权公式，把 $N$ 进范数写成所有无穷位点的乘积。嵌入下末对角元的绝对值为 $1$ 或 $N^{-1}$，共轭位点的范数一条件给出逆因子，故每个位点的贡献至多为 $N^{w_i(\tau)}$。由 $w_i(\tau)\le2b$ 和位点数 $f$，乘积至多为 $N^{2fb}$。 [引用引理 · 对角元 $N$ 的秩参数单调性](/proof/notes?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean#l451-issplitlevelnorm_detcharat_diagn_anti) · [Lean 源码 · 代入对角元和权上界](/?file=src%2FNew%2FColumns%2FTwistedHeckeType.lean&view=source&end=41#L31)

### L46 Data.name_lastColDatum_mem_raises

固定 $j<m$。在不由所选 $N$ 进嵌入直接诱导的位点上，将 datum 乘以整矩阵末列模 $N$ 等于末基向量的指标。令 $c_0=(1+\sqrt{-d})/2$，取 $c\in\mathbb Z$ 提升 $c_0$ 在所选嵌入下的剩余类，置 $a_0=c_0-c$。则 $a_0$ 在诱导位点约化为零，而 $\bar a_0$ 的约化为 $1-2c$。因为 $N\nmid2d$，平方根 $\sqrt{-d}$ 的约化非零，所以这个共轭剩余值也非零。乘以 $d$ 后仍非零，故 $|\iota_N(\bar a_0d)|_N=1$。在加指标所涉及的共轭位点上，$\bar a_0$ 的约化为零。 [Lean 源码 · 选择二次整元并比较两套剩余值](/?file=src%2FNew%2FColumns%2FTwistedHeckeType.lean&view=source&end=57#L43)

对有限剩余指标作 Fourier 展开。乘以模数的清分母因子后，每项成为真空的平移；平移参数乘 $a_0$ 后在 $N$ 上为整。这里 Fourier 平移本身满足该整性，原 datum 经真空投影后余下的平移也满足它，或者投影项为零。于是清分母后的 datum 属于 $\mathrm{Std}_{a_0}$。由标准 datum 的 gauge 界及 $|\iota_N(\bar a_0d)|_N=1$，它不增加规范。清分母因子的逆范数至多为 $N^{2f n_j n_{j+1}}$，而秩的尺度界使 $2f n_j n_{j+1}\le fb$，故原 datum 作用时最多乘 $N^{fb}$。 [引用引理 · 指标的有限 Fourier 展开](/proof/notes?file=src%2FNew%2FCurve%2FIntegralVacuum.lean#l19-isadmissiblecomb_name) · [引用引理 · 标准 datum 的局部范数界](/proof/notes?file=src%2FNew%2FCurve%2FConjugatesOfJets.lean#l137-parametersmem_raises_of_standarddata) · [Lean 源码 · 将平移放入标准模并恢复分母](/?file=src%2FNew%2FColumns%2FTwistedHeckeType.lean&view=source&end=74#L58)

[Lean 源码](/?file=src%2FNew%2FColumns%2FTwistedHeckeType.lean&view=source&end=76#L46)

### L82 Data.chain₂_pairTranslates_eq_smul_chain

固定扭转。令 $F$ 为层素数处的 Fourier 算子，$d_j$ 为第 $j$ 级末坐标的有限对角点。对任意 datum 族及分歧列 $\phi$，先在每两个连续 datum 上使用平移和展开。该公式把模 $N$ 的两侧平移和变为 $\sum_y\mathbf b_y\otimes\mathbf c_y$ 的形式，其中 $\mathbf b_y$ 是末列指标、$\mathbf c_y$ 是末行与 $y$ 的加法特征标。两套位点代表的差由 $d_j$ 的相应对角因子修正。利用提升对两端群作用的等变性，可把这些因子收进每级核的 datum 和行列式特征标系数。 [数学证明 · 配对平移和的有限展开](/proof/notes?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean#l479-issplitleveltranslatesum_eq_sum_name) · [Lean 源码 · 展开配对链并移动对角点](/?file=src%2FNew%2FColumns%2FTwistedHeckeType.lean&view=source&end=95#L78)

分歧条件允许应用配对复合引理。若某个 $y$ 在任一相关位点没有非零坐标，中心平移差使该项为零。其余 $y$ 可由局部整可逆矩阵移动到末基向量，等变性使它们给同一项。末行与末列的指标由对角共轭互换，这将每对提升中的一次 Fourier 算子移到输入，产生一个 $\mathbf b$ 末列 datum 的普通提升链及输入 $F^{\varrho+1}\phi$。这些步骤只留下与各级权和层有关的共同标量 $t$。按各对整理它的特征标因子，使用整局部行列式特征标平凡、秩参数单调性和上一条范数界，得到每对至多 $N^{4fb}$。计数因子为整数，$N$ 进范数至多为一。用 $m=2(\varrho+1)$ 得 $|\iota_N(t)|_N\le N^{2mfb}$。 [数学证明 · 分歧列上的配对复合](/proof/notes?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean#l233-issplitlevelcompupto_pairs_eq_smul) · [Lean 源码 · 验证两条等变律并估计共同标量](/?file=src%2FNew%2FColumns%2FTwistedHeckeType.lean&view=source&end=106#L96)

[Lean 源码](/?file=src%2FNew%2FColumns%2FTwistedHeckeType.lean&view=source&end=106#L82)

### L113 Data.gaugeLe_Bmu_at_N

给定扭转 $\vartheta$ 的好 datum $\Psi$，假定 $\phi$ 分歧且 $F^{\varrho+1}\phi$ 在 $d_0$ 的 Weyl 格中为整。对好 datum 的每项，配对公式把链化为上一条的普通链。各级修改为先乘末列指标，再施加 $(d_j,d_{j+1})$ 的 Weil 作用。共轭后的层在有关位点保持末基向量模 $N$，故修改后的 datum 与层作用相容，仍可按双陪集展开。 [Lean 源码 · 配对公式与共轭层的末列不变性](/?file=src%2FNew%2FColumns%2FTwistedHeckeType.lean&view=source&end=135#L113)

每次提升相对于 $d_j,d_{j+1}$ 最多乘 $N^{fb}$，共 $m$ 次；好 datum 的系数在 $N$ 处为整，超度量不等式保持同一界。再乘配对标量的 $N^{2mfb}$ 上界，总界为 $N^{3mfb}$。末端的对角平移给出分支指数所需的局部因子，与限制到 $Y_m$ 的缩放抵销，其余整数分支矩阵保持此界。因此 $B_\mu(\vartheta,\Psi)\phi$ 在每个有限点的 gauge 均满足该界。 [Lean 源码 · 分阶段相乘并合并标量](/?file=src%2FNew%2FColumns%2FTwistedHeckeType.lean&view=source&end=123#L116) · [引用引理 · 对角平移下的末端分支](/proof/notes?file=src%2FNew%2FSeesaw%2FLiftCharacters.lean#l20-datagaugelerestricttoy_of_diag)

## 局部 Hecke 算子的整模型

### L146 Columns.hasType_markOperator

设 $p$ 为素数，并在所选 $p$ 进嵌入下固定标记集 $\Lambda$ 和 $l\in\Lambda$。记 $W$ 为 $l$ 的赋值环。假设给定从 $W$ 到嵌入赋值环的扭转数据 $T$，其素数为 $p$ 且 $p$ 在目标环中非单位。扭转指标与后面定义的 $Q$ 双射，偶指标对应权嵌入，奇指标对应权嵌入复合共轭。缩放指数 $A_l$ 必须等于 $a$ 乘偶指标个数，并假设 `HeckeSizes` 的尺度条件成立。 [扭转数据的定义](/proof/notes?file=src%2FNew%2FTwistedHecke%2FTwistingData.lean#l25-twistingdata) · [尺度条件](/proof/notes?file=src%2FNew%2FTwistedHecke%2FCounting.lean#l163-heckesizes)

取 $r=\mathfrak r$，将 $X_0$ 的指标识别为 $k$ 个坐标，令 $D_r=\operatorname{diag}(pI_r,I_{k-r})$。取保留由这两个坐标块给出的模极大理想旗标的 parahoric 子群 $\mathcal P$。对 $\beta\in\mathrm{GL}_k(W)$，$D_r^{-1}\beta D_r$ 在 $l$ 处整且逆也整，当且仅当 $\beta\in\mathcal P$。逐块计算得到右上块的模 $p$ 零条件，因为 $v_l(p)=1$。于是对局部 Hecke 双陪集按右乘最大紧子群取商，所得陪集由 $\mathrm{GL}_k(W)/\mathcal P$ 参数化。 [Lean 源码 · 逐块检查整性并验证对角代表属于双陪集](/?file=src%2FNew%2FColumns%2FTwistedHeckeType.lean&view=source&end=181#L153)

**整坐标。** 对列层取在 $p$ 上为整的类代表 $\rho_x$。层的有理稳定子平凡，所以列由每个 $\rho_x$ 上的权空间坐标唯一确定。在这些代表上，Weyl 格条件就是各坐标落在 $\mathcal O_\iota$。用有理点协变性和右层不变性传播到任意有限点，故 $\mathcal O_\iota$ 坐标的像恰为整列模。记从坐标到列的映射为 $f$。 [Lean 源码 · 无稳定子的类代表坐标与整条件](/?file=src%2FNew%2FColumns%2FTwistedHeckeType.lean&view=source&end=208#L182)

**算子的矩阵。** 对每个类 $x$ 和每个 Hecke 分支 $b$，将相应平移点分解为有理点 $\gamma_{x,b}$、一个类代表和右层元素。从 $l$ 的分量得到 $\gamma_{x,b}=\beta_bD_r g_{x,b}$，其中 $g_{x,b}$ 局部整且可逆。记 $Q$ 为诱导 $l$ 或 $\bar l$ 的顶位点集。在 $Q$ 内，初始权只含高度一的列，故相应 Schur 矩阵是 $a$ 次对称幂。该因子依位点为正向嵌入或逆转置，经 $p^{A_l}$ 缩放后，$D_r$ 在单项式上的作用恰为 $p^{\mathrm{depth}}$。在 $Q$ 外，类代表在其他相关位点的整性给出可逆整矩阵；权为零的位点直接贡献恒等。于是把坐标按 $Q$ 与其补集拆开后，$Y_l f=fA$，其中 $A$ 是抽象 Frobenius 扭转 Hecke 引理中的矩阵。 [Lean 源码 · 分离非扭转和扭转权，并逐单项式识别对角指数](/?file=src%2FNew%2FColumns%2FTwistedHeckeType.lean&view=source&end=235#L218)

还需验证分支标签的注入性。若两个分支给同一个目标类和同一个抽象定理所需的 parahoric 陪集，类代表分解及块整性判据使两个有理元的比落在相应的列层稳定子。由稳定子平凡、类代表唯一性及 $\mathcal P$ 的判据，两个原类和两个 Hecke 陪集分别相同。这样可将抽象指标界沿 $f$ 传给列模。其坐标数是 $\dim_{\mathbb C}\mathcal C$，故 $Y_l$ 保持整列，且 $Y_l\mathcal A+p^s\mathcal A$ 的指数整除 $p^c$，其中 $c\le(z+xs+y)\dim_{\mathbb C}\mathcal C$。 [Lean 源码 · 分支标签的注入性和双陪集覆盖](/?file=src%2FNew%2FColumns%2FTwistedHeckeType.lean&view=source&end=217#L209) · [数学证明 · 扭转 Hecke 矩阵的初等因子](/proof/notes?file=src%2FNew%2FTwistedHecke%2FElementaryDivisors.lean#l217-twistingdatahastype_twisted_hecke)

[Lean 源码](/?file=src%2FNew%2FColumns%2FTwistedHeckeType.lean&view=source&end=239#L146)
