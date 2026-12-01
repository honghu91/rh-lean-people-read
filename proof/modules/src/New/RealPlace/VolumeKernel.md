# 同余加权计数与实位框架体积

同一个补齐后的框架矩阵得以在有限位比较格的相对指数，也在无穷位控制 Schur 权里的体积比。下文用 $o=\varrho$、$n=o+1$、$k=\dim X_0$，并记 $F=(e_0,\ldots,e_{o-1},z)$ 为框架。 [数学证明 · 框架、层与补齐矩阵](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l318-fillingpaddedleading)

实位体积计算先用 Hermitian 部分控制行列式，再对正定矩阵的逐行秩一扰动积分。 [数学证明 · Ostrowski–Taussky 不等式](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean#l97-ostrowski_taussky) · [数学证明 · Hua 行列式积分](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean#l192-hua_integral_le)

## 有限位的整列与同余

### L20 Filling.tsum_inv_index_pow_le_of_congr

令 $R=\widehat{\mathcal O}_E$，取整伊代尔 $c$，记 $d=[R:cR]$。设指标集为 $B$，每个 $Y(a)$ 是 $h$ 行、$t+s$ 列的整矩阵，$m$ 是本原的 $(t+s)\times t$ 整矩阵。令 $M_a=Y(a)mR^t$。设 $cR^h\subseteq K$ 且 $[M_a:M_a\cap K]\mid n(a)$。若 $B$ 的任一非空子集上所有 $Y(a)$ 的对应列都模 $K$ 相同，假设该子集大小至多为 $x$。约定以下和在 $B$ 上取，正指数时零的倒数权取零，零次幂取一。则对 $l\ge t$，

$$
\sum_a \big(n(a)^l\big)^{-1}\le d^{h(h+s)}x.
$$

先把 $m$ 补成整可逆矩阵 $U$ 的前 $t$ 列，因而 $Y(a)U=(Y(a)m,V_a)$，其中 $V_a$ 有 $s$ 列。对 $(Y(a)m)^{\mathsf T}$ 做整 Hermite 化，可取 $h$ 个整向量 $u_{a,1},\ldots,u_{a,h}$ 生成 $M_a$。以这 $h$ 个向量和 $V_a$ 的 $s$ 个列向量模 $cR^h$ 的同余类对所有 $a$ 分组。因为 $[R^h:cR^h]=d^h$，组数至多 $d^{h(h+s)}$。 [引用引理 · 赋值环对上的 Hermite 化](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean#l58-isvaluationpairhermite) · [Lean 源码 · 对整生成元及剩余列做第一次分组](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=36#L20)

固定一组 $D$，令 $M=\sum_{a\in D}M_a$。各 $M_a$ 的生成元模 $K$ 相同，因此它们在 $R^h/(R^h\cap K)$ 中都有与 $M$ 相同的像。令 $b_D=[M:M\cap K]$，它是正的有限整数，且 $b_D\mid n(a)$。再按 $Y(a)m$ 的 $t$ 列在 $M/(M\cap K)$ 中的同余类分组，这次至多有 $b_D^t$ 组。同一个小组中，$Y(a)U$ 的前 $t$ 列模 $K$ 相同，后 $s$ 列模 $cR^h$ 相同。所以所有列均模 $K$ 相同，再右乘整矩阵 $U^{-1}$，$Y(a)$ 本身也有这个性质。由假设，每小组元素数至多为 $x$，每项的权至多 $b_D^{-l}$。因此这一大组的权和至多 $b_D^{t-l}x\le x$。乘上第一次的组数即得结论。 [数学证明 · 按余类对非负权求和](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l276-fillingtsum_le_of_colouring) · [Lean 源码 · 用公共格指数限制权重，再做第二次分组](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=48#L37)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=48#L20)

### L55 Filling.HasLevel.middle_shared_vector_le

设 $\gamma$ 有层 $j$，$Y=P_j(Z(\gamma))$。取 $y=\gamma F Y^{-1}\mathbf e_b$，指标 $b$ 满足 $b\ge j$ 或 $b=o$。若 $b\ge j$，共有框架向量引理给出 $y\in\operatorname{span}(F)$，所以对偶各向同性坐标和 $X_0$ 坐标均为零。若 $b<j$ 且 $b=o$，则 $j=n$，$Y=Z(\gamma)$，故 $Z(\gamma)Y^{-1}\mathbf e_o=\mathbf e_o$。由中间部分的范数等式，对偶各向同性坐标仍为零，并且各无穷位有

$$
N\sum_{a\in X_0}|\Phi_v(y_a)|^2
=1-N^2|\Phi_v((Y^{-1})_{oo})|^2\le1 .
$$

用 $N\ge5$ 即得 $5\sum_{a\in X_0}|\Phi_v(y_a)|^2\le1$。 [数学证明 · 共有向量与逆矩阵的列](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l413-fillinghaslevelexists_shared_frame_vector) · [数学证明 · 中间部分的范数等式](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l215-fillingnorm_sq_middle_part_eq) · [Lean 源码 · 分两类指标估计](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=61#L55)

### L63 Filling.col_eq_zero_of_norm_lt_one

设有理列 $\ell$ 在类 $c$ 的 $X_0$ 格中，即 $C_{c,X_0}\ell_f$ 整。因为这个类坐标变换把格中的 Hermitian 形式拉回单位形式，$\ell^*\ell$ 的有限位像等于一个整列的自配对，故 $\ell^*\ell$ 是代数整数。它在每个无穷位的像为 $\sum_a|\Phi_v(\ell_a)|^2<1$。如果它非零，绝对域范数是正整数，但各位绝对值的乘积给出绝对域范数小于一。因此 $\ell^*\ell=0$，再由正定性得 $\ell=0$。 [数学证明 · 类 $X_0$ 坐标的 Gram 等式](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l98-fillinggram_classcoordx₀) · [引用引理 · 整元在所有位的绝对值小于一必为零](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean#l18-eq_zero_of_norm_%CF%86) · [Lean 源码 · 对该列的自配对应用范数判据](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=68#L63)

### L70 Filling.IsLabelledTerm.eq_of_frameImage_eq

设 $p=(c',\gamma)$、$p'=(c'',\gamma')$ 都是相同左类 $c$、相同层和相同标签 $t$ 的保留代表。设 $u,u'\in\mathcal U_c^0(g)$ 且 $u\gamma F=u'\gamma'F$。左乘这些幺幂元保留各自有限约化。设所得两项的有限相对位置为 $K,K'$。它们在类格坐标中有同一框架像，所以 $(K')^{-1}K$ 固定框架。它属于整 Bessel 子群，故两个约化在 $G_{\rm res}/\overline{\mathcal S}$ 中有同一个陪集。它们在 $\overline{\mathcal S}$ 的分量又都是 $t$，因此整个约化相等。对两项使用相同约化下的框架唯一性，得到 $c'=c''$，并且 $u\gamma$ 与 $u'\gamma'$ 相差一个右侧的 $\mathcal U_{c'}^0(g)$ 元。原两项在同一双陪集中，而它们都选为该双陪集的代表，所以 $p=p'$。 [数学证明 · 同一约化和框架给出类与右幺幂的唯一性](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l309-fillingtermsovereq_and_mem_classunip₀) · [Lean 源码 · 先比较 Bessel 陪集和标签，再比较双陪集代表](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=81#L70)

### L87 Filling.HasLevel.exists_frameImage_toRows₂_eq_add

设 $\gamma,\gamma'$ 同层 $j$，且有相同 $Z=Z(\gamma)=Z(\gamma')$。记 $Y=P_j(Z)$，$t=g^{-1}Y^{-1}$。令 $\xi$ 为 $Z$ 的某些各向同性行组成的矩阵，其中包含指标 $a<\min(j,o)$ 的各行。由于 $Z$ 相同，两框架像的 $z$ 与对偶各向同性坐标相同。记它们的 $X_0$ 坐标差为 $x$，$C=C_{c,X_0}$。题设说有限位的中间部分之差，转成共轭列后，落在 $g$ 乘 $\xi_f^*$ 的整列格与 $t_f^*$ 的整格原像之和。逐行取系数后，这给出一个整矩阵 $\Lambda$，使 $(Cx_f-g\Lambda \xi_f)t_f$ 整。 [Lean 源码 · 将两类有限位余项写成逐行的整性条件](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=102#L87)

先给 $C$ 作本原化，取 $a$ 使 $Ca$ 本原，取整左逆 $P$ 满足 $P Ca=I$。系数取 $aP\Lambda$ 时，第一个矩阵 $CaP\Lambda$ 整，第二个矩阵 $(Cx_f-gCaP\Lambda\xi_f)t_f$ 是原整矩阵左乘 $CaP$，因为 $CaPC=C$。两个整性条件都是有限阿代尔参数的开条件，利用有理矩阵在有限阿代尔矩阵中的稠密性，可换成有理系数 $\mu$ 同时满足二者。因此 $C\mu_f$ 整，且 $C L_f$ 整，其中 $L=(x-g\mu\xi)t$。 [数学证明 · 本原化给出整左逆](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean#l68-exists_preimagelattice_eq_collattice) · [Lean 源码 · 在两个整性开条件内取有理逼近](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=111#L103)

当 $b\ge j$ 或 $b=o$，框架列与原各向同性空间正交，所以 $\xi Y^{-1}\mathbf e_b=0$。于是 $L$ 的第 $b$ 列就是两个受控的 $X_0$ 列之差除以 $g$。两列每个无穷位的范数至多 $1/\sqrt5$。用 $g\ge1$，差除以 $g$ 的平方范数至多 $4/(5g^2)<1$。因该列在类 $c$ 的格中，它必为零。因此 $L$ 只在 $a<\min(j,o)$ 的列上有贡献，对应 $Y$ 的行都在 $\xi$ 中。令 $L_{\rm sel}$ 依照 $\xi$ 的选行取 $L$ 的列，便有 $LY=L_{\rm sel}\xi$。重排 $L=(x-g\mu\xi)g^{-1}Y^{-1}$，得到 $x=g(\mu+L_{\rm sel})\xi$，且 $C(\mu+L_{\rm sel})_f$ 整。 [共有框架列的中间坐标界](/proof/notes?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean#l55-fillinghaslevelmiddle_shared_vector_le) · [范数小于一的整列消失](/proof/notes?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean#l63-fillingcol_eq_zero_of_norm_lt_one) · [Lean 源码 · 用各位短向量消去其余列，得到准确的平移](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=122#L112)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=122#L87)

## 实位体积及其可积上界

### L131 frameVolume

在实位归一化形式 $J_1$ 下，令 $V_-=(1-J_1)F$。其列 $e_a-e_a^*$ 和 $2z$ 张成最大负定空间。定义

$$
\Delta(y)=|\det(V_-^* y^{-1}F)|.
$$

这是把逆移后的框架与该负定基作 Euclidean 配对后得到的体积权。 [Lean 源码 · 取负定基与逆移框架的配对行列式](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=131#L129)

### L135 frameX₀Part

令 $F_0$ 为正定子空间 $X_0$ 的标准列。$\mathrm{frameX}_0(y)=F_0^*yF$，即 $yF$ 各列在 $X_0$ 方向上的坐标矩阵。 [Lean 源码 · 取框架像的 $X_0$ 坐标](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=135#L133)

### L138 frameVolume_pos

若 $V_-^*y^{-1}Fx=0$，则 $w=y^{-1}Fx$ 在负定空间的 Euclidean 正交补中，也就是 $J_1$ 的正特征空间。这里非零向量的 $J_1$ 自配对为正。但由 $y$ 的酉性及框架自配对，$w^*J_1w=(Fx)^*J_1(Fx)=-|x_o|^2\le0$。所以 $w=0$，再用 $y$ 可逆且 $F$ 有左逆，得 $x=0$。因此配对矩阵可逆，$\Delta(y)>0$。 [Lean 源码 · 用正负空间的自配对排除零核](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=144#L137)

### L154 frameVolume_mul_left

若 $u\in\mathcal U^0$，则 $u^{-1}F=F$，故 $(uy)^{-1}F=y^{-1}F$。代入体积的定义得到 $\Delta(uy)=\Delta(y)$。 [Lean 源码 · 框架固定子群保持体积](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=156#L152)

### L158 continuous_frameVolume

群上的取逆、矩阵乘法和行列式连续，复数的绝对值也连续。它们的复合给出 $\Delta$ 的连续性。 [Lean 源码 · 组合连续映射](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source#L158)

### L164 exists_kernel_frameVolume_le

设 $\mathrm{besselSize}(y)\le\theta$，且 $Z$ 的前 $j$ 阶主块 $z_j$ 可逆。令 $E_j$ 为前 $j$ 个框架坐标的嵌入矩阵，$I=FE_j$。给定列嵌入 $e:\sigma\hookrightarrow\{0,\ldots,j-1\}$，记其矩阵为 $E_e$，并令 $s=|\sigma|$。固定可逆 $R$ 和矩阵 $V$。要统一控制所有满足 $Z(\gamma)=Z$、具有正常形 $j$，且

$$
F_0^*\gamma I=V+A R E_e^* z_j
$$

的 $\gamma$ 所给出的体积权 $(\Delta(y)/\Delta(\gamma^{-1}y))^{k+n}$，其中参数为矩阵 $A$。 [Lean 源码 · 给定框架主块及 $X_0$ 上的仿射变化](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=171#L160)

用 Bessel 大小的代表引理取 $\omega\in\mathcal U$ 使 $\|\omega y\|\le\theta$，于是 $\theta>0$。$\omega$ 的框架矩阵为上单位三角。令 $T$ 为此前 $j$ 阶主块乘 $\theta$，得 $\det T=\theta^j$。按原坐标次序排列所选行列后，$E_e^*TE_e$ 同样上三角且对角均为 $\theta$，故 $\det(E_e^*TE_e)=\theta^s$。定义 [Bessel 大小给出范数代表](/proof/notes?file=src%2FNew%2FRealPlace%2FFrameNorm.lean#l38-exists_norm_le_of_besselsize_le)

$$
B=(V_-^*y^{-1}F)^{-1}V_-^*y^{-1},\qquad
t=\gamma I z_j^{-1},\qquad p=ZE_j z_j^{-1}.
$$

于是 $BF=I_n$、$F^*J_1t=p$、$E_j^*p=I_j$。又 $\Delta(\gamma^{-1}y)/\Delta(y)=|\det(B\gamma F)|$。令 $M=Bt z_j-E_j$。对 $b<j$，$B\gamma F\mathbf e_b=(I_n+Mp^*)\mathbf e_b$。对 $b\ge j$，正常形给出 $\gamma FY_b=FX_b$，其中两向量在高于 $b$ 的坐标为零，且 $|(X_b)_b|=(Y_b)_b=1$。由于前 $j$ 列在此情形均为各向同性框架列，$p^*X_b=t^*J_1\gamma FY_b=0$，故 $B\gamma FY_b=(I_n+Mp^*)X_b$。这些换基三角矩阵的行列式模均为一。因此

$$
|\det(B\gamma F)|=|\det(I_n+Mp^*)|
=|\det(I_j+p^*M)|=|\det(p^*Bt z_j)|.
$$

[Lean 源码 · 用正常形把行列式缩到前导块](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=212#L172)

令 $C=Tp^*B$、$\Theta=-CtT^*$、$Y=J_1tT^*-C^*$、$W=F_0^*Y$。由 $F^*Y=0$，$Y^*J_1Y=W^*W$。记 $\eta=z^*I z_j^{-1}T^*$，这里 $z$ 是单位末框架列。展开 $Y^*J_1Y$ 得

$$
\Theta+\Theta^*-(I_j+W^*W)=\eta^*\eta+(Cy)(Cy)^*-I_j.
$$

在这一步用到 $t^*J_1t$ 来自 $I^*J_1I$ 的负末项，而且 $C J_1 C^*=-(Cy)(Cy)^*$，因为 $By$ 的行来自负定空间。取 $Q_0=\theta^{-1}(\omega y)^{-1}I$。由于 $\|\omega y\|\le\theta$ 且酉群上的逆元有相同的算子范数，$\|Q_0\|\le1$。而 $Q_0 T=y^{-1}I$，故 $(Cy)Q_0=I_j$。Bessel 的矩阵不等式给出 $(Cy)(Cy)^*\succeq I_j$。于是上述右边半正定，Ostrowski–Taussky 不等式给出

$$
\det(I_j+W^*W)\le 2^j|\det\Theta|.
$$

[引用引理 · Bessel 的矩阵不等式](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean#l93-possemidef_bessel) · [引用引理 · Ostrowski–Taussky 行列式不等式](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean#l97-ostrowski_taussky) · [Lean 源码 · 展开 Hermitian 部分并用有界右逆给出半正定性](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=233#L213)

设 $S_0=R E_e^* T^* E_e$ 及 $c_0=(V z_j^{-1}T^*-F_0^*C^*)E_e$。题设的仿射等式给出 $G:=W E_e=A S_0+c_0$。因为 $E_e$ 是列等距嵌入，$WW^*\succeq GG^*$，所以 $\det(I+G^*G)\le\det(I+W^*W)$。另一方面，$|\det\Theta|=\theta^{2j}|\det(B\gamma F)|/|\det z_j|$。这两条与上面的行列式不等式结合，可取可测核

$$
K(A)=\left(\frac{(2\theta^2)^j}{|\det z_j|}\right)^{k+n}
\det(I_s+G^*G)^{-(k+n)} .
$$

由于 $|\det S_0|=\theta^s|\det R|$ 且 $s\le n$，对 $k$ 个复矩阵行使用 Hua 积分界，得到

$$
\int K(A)\,dA
\le\left(\frac{(2\theta^2)^j}{|\det z_j|}\right)^{k+n}
\left(\frac{\pi^s}{s!\,\theta^{2s}|\det R|^2}\right)^k .
$$

[引用引理 · 半正定矩阵的行列式单调性](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHaarUnique.lean#l71-norm_det_le_norm_det_of_possemidef) · [引用引理 · Hua 行列式积分界](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean#l192-hua_integral_le) · [Lean 源码 · 构造核并代入 Hua 积分](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=191#L186) · [Lean 源码 · 比较限制到所选列后的 Gram 行列式](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=235#L234)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=235#L164)

### L237 frameX₀Part_unipotentOf_inv_mul

写 $u=\mathrm{unipotentOf}(q)$。分块相乘，$u^{-1}$ 对向量的 $X_0$ 分量增加 $q_1^*$ 乘其对偶各向同性坐标。$\gamma F$ 的这些坐标恰是 $Z(\gamma)$ 的前 $o$ 行。因而

$$
\mathrm{frameX}_0(u^{-1}\gamma)=\mathrm{frameX}_0(\gamma)+q_1^*\mathrm{xRows}(Z(\gamma)).
$$

[Lean 源码 · 展开逆幺幂元的中间坐标](/?file=src%2FNew%2FRealPlace%2FVolumeKernel.lean&view=source&end=239#L237)
