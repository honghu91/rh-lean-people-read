# 开胞腔上的 Bessel 核均方估计

记 $o=\varrho$、$n=o+1$、$k=\dim X_0$、$r=k+2o+1$。这里 $W$ 是完整 Bessel 向量，坐标集为 $I$，形式次数为 $\deg>0$。框架矩阵 $Z$ 的开胞腔由 $\mathfrak g(Z)=|\det Z|^2-|D_o(Z)|^2>0$ 刻画。 [开胞腔和判别量的等价描述](/proof/notes?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean#l57-gramdiscreal_eq "从这组定义或引理的第一条中文小节开始")

开胞腔的代表矩阵可显式写出。它保持 Hermitian 形式，并把具有同一 Gram 数据的元素整理成两个框架稳定子之间的代表。 [数学证明 · 开胞腔截面](/proof/notes?file=src%2FNew%2FRealPlace%2FGramSection.lean)

用 Gram 数据的一个小邻域做积分，再逐坐标取 Sobolev 迹，就能在固定的截面点使用 Schur 导数界。 [数学证明 · 固定截面的均方估计](/proof/notes?file=src%2FNew%2FRealPlace%2FSobolevCell.lean)

移去 Bessel 子群的左因子时，向量积分只经过一个固定的酉变换。 [数学证明 · Bessel 积分的范数不变性](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBessel%2FBesselNormInvariance.lean#l15-isbesselfunctionenorm_integral_bessels_mul)

所用的紧积分域来自幺幂范数球中体积增长缓慢的一层。 [数学证明 · 构造紧积分域并统一控制轨道纤维](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean#l162-exists_tube)

### L16 BesselSystem.open_cell

设 $Z=Z(\gamma)$ 在开胞腔，且 $y_0,\gamma^{-1}y_0$ 都在框架盒 $\operatorname{Box}(\rho)$ 内。设 $\rho$ 至少为 Bessel 系统的基准尺度 $B$。令 $g_0=\mathfrak g(Z)$ 与 $M=\rho^{9n}/g_0$。两端的框架范数给出 $|Z_{ab}|\le\rho^2$，因而算子范数至多 $n\rho^2$。由行列式的算子范数界及 $n\le\rho$，有 $g_0\le|\det Z|^2\le\rho^{8n}$。因此 $M\ge\rho\ge B\ge8r$，且 $M^{-1}\le g_0$。令

$$
P_0=M^{9n},\qquad T=P_0^5,\qquad P=T^n.
$$

胞腔邻域引理给出 $\|Z^{-1}\|,\|Z\|,\mathfrak d(Z)^{-1/2}\le P_0$，其中 $\mathfrak d(Z)=1-|(Z^{-1})_{oo}|^2$。在 $Z$ 的 $P^{-6}$ 邻域，判别量仍至少为 $g_0/2$，且相应的三个界为 $P$。 [数学证明 · 两组框架向量控制 Gram 矩阵项](/proof/notes?file=src%2FNew%2FRealPlace%2FFrameNorm.lean#l92-norm_realframegram_le_mul) · [引用引理 · 开胞腔邻域的定量界](/proof/notes?file=src%2FNew%2FRealPlace%2FCellNeighbourhood.lean#l138-mem_opencell_and_bounds_of_near) · [Lean 源码 · 从近框架设定胞腔尺度](/?file=src%2FNew%2FRealPlace%2FOpenCellBound.lean&view=source&end=36#L23)

**选择紧域及随机平移。** 由开胞腔截面分解，写

$$
\gamma=a\,\gamma_Z\,b^{-1},
\qquad a,b\in\mathcal U^0\mathcal H .
$$

对尺度 $T$ 取管状域引理给出的紧集 $A$ 与 $\Omega\subset\mathcal U^0$，其中 $0<\nu_0(\Omega)<\infty$，且 $\Omega\{w:\|w\|\le T\}\subset A$。对每个 $y$，$\nu_0\{u:uy\in A\}\le T\nu_0(\Omega)$，而 $A$ 中的算子范数至多 $P^{20}$。在 $\mathcal H$ 的归一化 Haar 测度与 $\Omega$ 的归一化限制 Haar 测度下独立选 $h,u$，置 $t(h,u)=b(uh)^{-1}$。则 $t(h,u)\in\mathcal U^0\mathcal H$ 且 $\gamma t(h,u)=a\gamma_Z(uh)^{-1}$。 [引用引理 · 两侧固定框架群与开胞腔截面](/proof/notes?file=src%2FNew%2FRealPlace%2FGramSection.lean#l66-exists_eq_mul_gramsection_mul) · [引用引理 · 紧管状域及幺幂轨道的测度](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean#l162-exists_tube) · [Lean 源码 · 选取紧域和条件概率测度](/?file=src%2FNew%2FRealPlace%2FOpenCellBound.lean&view=source&end=52#L35)

**对完整核取均方。** 若 $\phi$ 有界可测，Bessel 函数在 $\mathcal U^0\mathcal H$ 下按酉表示变换。因此在对 $y\in A$ 积分之后，乘子 $a$ 和 $t(h,u)$ 只令两端坐标各经过一个固定的酉变换，Euclidean 张量范数保持。故所求均方等于对核 $W(\gamma_Z(uh)^{-1}y)\otimes\overline{W(y)}$ 取均方。对每个第二坐标 $i$，取测试函数 $1_A(y)\phi(y)\overline{W_i(y)}$。它可积，且支撑在范数至多 $P^{20}$ 的集合中。每个 $u\in\Omega$ 也满足 $\|u\|\le P^{20}$，因此可用截面的 Sobolev 积分界。使用 $P\ge B^5$ 的 Schur 导数估计，其常数为 $|I|/\deg$。对 $i$ 求和，并除以 $\nu_0(\Omega)$ 还原条件概率，得到

$$
\mathbb E_{h,u}\left\|
\int_A \phi(y)\,W(\gamma t(h,u)y)\otimes\overline{W(t(h,u)y)}\,dy
\right\|^2
\ \le\ \int |\phi(y)|^2\,d\lambda(y),
$$

其中 $\lambda$ 的密度为

$$
\frac{P^{2000n^2}|I|}
{\deg\,c_G(g_0/2)^{k-1}\nu_0(\Omega)}
\,1_A(y)\|W(y)\|^2.
$$

[引用引理 · 截面上的 Sobolev 积分界](/proof/notes?file=src%2FNew%2FRealPlace%2FSobolevCell.lean#l62-lintegral_gramsection_integral_le) · [Lean 源码 · 用酉变换消去两侧因子，再逐坐标做均方估计](/?file=src%2FNew%2FRealPlace%2FOpenCellBound.lean&view=source&end=73#L53)

**控制右端测度的总质量。** 若 $y,sy\in A$ 且 $s\in\mathcal U$，则 $\|s\|\le\|sy\|\|y^{-1}\|\le P^{40}$，故其框架矩阵每项至多 $P^{40}$。对 $\mathcal S$ 左不变的 $\|W\|^2$ 用框架矩阵的积分界，再用商空间平方积分为 $|I|$，得

$$
\int_A\|W\|^2\le T\nu_0(\Omega)(2P^{40})^{2n^2}|I|.
$$

代入密度后 $\nu_0(\Omega)$ 消去。由 $P=M^{45n^2}$、$T=M^{45n}$ 及 $M\ge2$，有 $P^{2000n^2}T(2P^{40})^{2n^2}\le M^{93600n^4+45n+2n^2}\le M^{10^5 n^4}$。因此 $\lambda$ 是有限测度，总质量至多

$$
M^{10^5 n^4}\frac{|I|^2}{\deg\,c_G(g_0/2)^{k-1}}=\mathrm{cellMass}(\gamma).
$$

[引用引理 · 从轨道纤维与框架矩阵界控制加权积分](/proof/notes?file=src%2FNew%2FRealPlace%2FSobolevCell.lean#l38-lintegral_mul_le_of_framematrix_le) · [Lean 源码 · 验证紧域上的范数界并计算质量](/?file=src%2FNew%2FRealPlace%2FOpenCellBound.lean&view=source&end=46#L42) · [Lean 源码 · 合并开胞腔尺度的幂次](/?file=src%2FNew%2FRealPlace%2FOpenCellBound.lean&view=source&end=75#L74)

**证明紧域包含所需的支撑。** 固定 $u\in\Omega$ 和 $h\in\mathcal H$。设 $y\in\operatorname{Box}(\rho)$ 且 $\mathrm{besselSize}(\gamma t(h,u)y)\le\rho$。令 $z=(uh)^{-1}y$。因为 $uh$ 固定框架，$z$ 仍在框架盒中；又 Bessel 大小在 $\mathcal S$ 的左作用下不变，所以 $\mathrm{besselSize}(\gamma_Z z)\le\rho$。取 $w\in\mathcal U$ 使 $\|w\gamma_Z z\|\le\rho$，并设 $Z'=Z(w\gamma_Z)$。由两套框架的范数界，$|Z'_{ab}|\le\rho^2$。左幺幂作用保持判别量，故 $Z'$ 仍有判别量 $g_0$，可用同一尺度得 $\|(Z')^{-1}\|\le P_0$。 [数学证明 · 在幺幂轨道取到大小的界](/proof/notes?file=src%2FNew%2FRealPlace%2FFrameNorm.lean#l38-exists_norm_le_of_besselsize_le) · [Lean 源码 · 用两套有界框架控制移动后的 Gram 矩阵](/?file=src%2FNew%2FRealPlace%2FOpenCellBound.lean&view=source&end=87#L76)

令 $F$ 为原框架的列矩阵，$F'$ 为对偶补框架的列矩阵，后者的前 $o$ 列是 $e_a^*$。置 $Y'=\mathrm{sectionCoeff}(Z^*,Z)$ 及 $D_s=\operatorname{diag}(1,\ldots,1,\sqrt{\mathfrak d(Z)})$。截面的显式列公式给出

$$
z^{-1}F'=\bigl(z^{-1}(w\gamma_Z)^{-1}F(Z')^{-*}-z^{-1}F Y'\bigr)D_s^{-1}.
$$

确实截面公式先给出右边以 $\gamma_Z^{-1}FZ^{-*}$ 代替 $(w\gamma_Z)^{-1}F(Z')^{-*}$，再由 $Z=\mathrm{frameMatrix}(w)^*Z'$ 和 $w^{-1}$ 对 $F$ 的作用得到上式。记号 $Z^{-*}$ 表示 $(Z^*)^{-1}$。两个框架矩阵 $z^{-1}(w\gamma_Z)^{-1}F,z^{-1}F$ 的列范数均至多 $\rho$。由系数公式 $\|Y'\|\le1+P_0^2$，而 $D_s^{-1}$ 在前 $o$ 个坐标上是单位阵，所以每个 $\|z^{-1}e_a^*\|$ 至多 $3n\rho P_0^2\le P_0^4$。原框架的列也满足该界。应用双框架的算子范数界，$\|z\|+1\le8nP_0^4\le T$。最后 $h$ 保持 Euclidean 范数，故 $\|hz\|\le T$，由 $y=u(hz)$ 得 $y\in A$。这证明条件概率下所需的支撑包含。 [引用引理 · 截面在框架与补框架上的显式列](/proof/notes?file=src%2FNew%2FRealPlace%2FGramSectionBounds.lean#l39-sectioncoeff "从这组定义或引理的第一条中文小节开始") · [数学证明 · 双框架向量范数控制整个算子范数](/proof/notes?file=src%2FNew%2FRealPlace%2FFrameNorm.lean#l64-norm_le_of_mem_framebox) · [Lean 源码 · 解出对偶框架列并验证落在紧域内](/?file=src%2FNew%2FRealPlace%2FOpenCellBound.lean&view=source&end=100#L88)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FOpenCellBound.lean&view=source&end=100#L16)
