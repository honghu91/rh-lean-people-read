# 有限位的单侧 Siegel 公式与筛系统

令 $T$ 为共轭稳定的有限位集合，$A=\prod_{w\in T}E_w$，$R$ 为其整环。以下把有限个有理向量的权重和转为二次曲面上的积分，再将全局振幅和控制在有限位的顶层核之下。记 $n=o+1$、$k=|\kappa|$、$f=|\Sigma_\infty(E)|$。 [有限位格层与尾向量](/proof/notes?file=src%2FNew%2FFilling%2FStandardLevel.lean) · [有限位相关张量与顶层核](/proof/notes?file=src%2FNew%2FFilling%2FTopFloor.lean)

有限位筛可以和各无穷位的频带界相乘，再用单侧 Poisson 不等式逐个处理公共坐标。 [阿代尔上的逐坐标筛](/proof/notes?file=src%2FNew%2FFilling%2FGlobalSieve.lean#l172-fillingsieve)

## 从有理向量和到局部曲面积分

### L16 Filling.exists_step_function

设 $H\le\mathrm{GL}_r(R)$，$s$ 为有限指标集。对每个 $z\in s$，假设 $p_z$ 附近各点的整个 $H$ 轨道上都有 $f\ge c_z$。取一个足够小的 $A$ 单位 $u$，使 $p_z+uR^r$ 都落在相应邻域内，并使这些盒子都包含于 $u^{-1}R^r$。这种 $u$ 存在，因为整向量球紧、指标集有限，且 $A$ 的单位在零附近稠密。 [Lean 源码 · 选共同小半径与共同紧支撑](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=24#L13)

定义 $\Phi(x)$ 为所有满足 $Hx\cap(p_z+uR^r)\ne\varnothing$ 的 $c_z$ 的最大值，空集取零。轨道条件给出 $\Phi\le f$，恒等元给出 $\Phi(p_z)\ge c_z$。由于 $H$ 保持 $uR^r$ 及 $u^{-1}R^r$，这个函数在 $uR^r$ 的平移下不变，且支撑包含于紧盒 $u^{-1}R^r$。按轨道定义也直接给出 $H$ 不变性。 [Lean 源码 · 以轨道与盒的交定义阶梯函数](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=33#L25)

[Lean 源码](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=33#L16)

### L47 Filling.IsFillingLevel.siegel_sum_le_lintegral_quadric

设每个无穷位 $|\Phi_v(t)|^2>N^2$。令 $\beta=(t\bar t-N^2)/N$，则 $\beta$ 自伴且全正。给定有限个 $(c,y)$，其中 $y^*y=\beta$，且类格坐标 $x=c.\mathrm{out}^{-1}y$ 在 $T$ 外整。设目标函数在各相应尾向量的邻域及其 $\mathcal H\cap K_T(g)$ 轨道上都至少为相应权 $c_{(c,y)}$。记这些权之和为 $W$。取上条的紧支撑阶梯函数 $\Psi$，满足 $\Psi\le f_{\mathrm{target}}$ 且在各选定尾向量处达到要求的下界。 [Lean 源码 · 定义正范数参数并选取阶梯函数](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=64#L43)

将 $\Psi$ 拉回到有限阿代尔向量，令 $\Phi_0(x)$ 等于 $\Psi(\mathrm{tail}(\pi_T,t_T,x_T))$ 乘上 $T$ 外整性的指标。该函数局部常值且有紧支撑，因为 $T$ 内坐标由紧尾向量支撑确定，$T$ 外坐标限制在整格内。列层在 $T$ 处通过 $\mathcal H\cap K_T(g)$ 作用，在 $T$ 外保持整格，故 $\Phi_0$ 对列层不变。范数为 $\beta$ 的类和因此可用一向量 Siegel 公式，并因列层自由性，类和中的稳定子权均为一。令

$$
C_\beta=|\mathcal C|\Delta_E^{1/4}
\prod_v\frac{\pi^k}{(k-1)!}\,\Phi_v(\beta)^{k-1}.
$$

公式给出类和为 $C_\beta\int F(z)\,dz$，其中 $F(z)$ 是 $\Phi_0(x)$ 对字符 $\psi_f(z(x^*x-\beta)/2)$ 的积分，$z$ 在自伴有限阿代尔中。由于 $\Phi_0$ 在给定向量上至少到达所给权，这个类和至少为 $W$。 [引用引理 · 一向量 Siegel 公式与其常数](/proof/notes?file=src%2FLib%2FSiegelWeil%2FOneVector%2FOneVector.lean#l41-classsum_norm_eq) · [Lean 源码 · 验证 Schwartz–Bruhat 性质、列层不变性并取类和](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=91#L65)

若 $W=0$，结论直接成立。否则 $F$ 可积。取 $r_0=(1+b^{-6})/(1+2^{-n})>1$，于是 $W<r_0 C_\beta|\int F|$。对 $\tau$ 近于 $t_T$，置 $a(\tau)=\tau\bar\tau/N-N-\beta_T$，它趋于零。把 $F(z)$ 乘以 $\psi_f(-z\,\operatorname{ext}_T a(\tau)/2)$，并把积分限制到 $\operatorname{codiff}(M)$。当 $(M,\tau)\to(0,t_T)$，字符趋于一，且给定 $z$ 最终属于该余不同集。由 $|F|$ 支配，所得积分的模趋于 $|\int F|$。因此在某共同邻域内，其模乘 $r_0 C_\beta$ 仍大于 $W$。同时可令 $L$ 足够小，使 $\tau\in t_T+L$ 时，$\Psi$ 在从尾向量参数 $t_T$ 改到 $\tau$ 的平移下不变。 [Lean 源码 · 截取余不同集并用支配收敛保留严格不等式](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=113#L82)

对固定的足够小闭开 $L$，令 $\Psi_L$ 为 $\Psi$ 乘上 $h(z,e)\in t_T+L$ 的指标。它连续且有紧支撑。任取 $a_0>\int\Psi_L\,d\mu_{-N}$。在前一步的邻域内选非零有理整数 $M$，并使 $M R$ 足够小，以对 $\Psi_L$ 使用自配对曲面的薄层上界。由 Fourier 正交性，余不同集上字符积分的模等于该集的体积乘上满足下列条件的向量所贡献的 $\Phi_0$ 积分。

$$
(x^*x-\beta-\operatorname{ext}_T a(\tau))/M\in\widehat{\mathcal O}
$$

把 $T$ 外变量积分掉，得到一个有限乘子 $v_M$。此时局部条件是 $y_T^*y_T-\tau\bar\tau/N+N\in M R$，即当前尾向量的自配对落在 $-N$ 附近的这一薄层。 [引用引理 · 余不同集上的有限 Fourier 正交性](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean#l309-enorm_integral_codifferent) · [引用引理 · 分离 $T$ 内外的向量积分](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean#l330-integralplacemass_near_quadric_off_places_le) · [Lean 源码 · 选共同薄层并应用 Fourier 正交性](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=142#L117)

对 $\tau\in t_T+L$ 积分。由于阶梯函数在此平移下不变，使用 $\Psi_L$ 和薄层估计，得到

$$
W\,\operatorname{vol}(L)\le
r_0 C_\beta\,\operatorname{vol}(\operatorname{codiff}(M))\,v_M\,
\mathrm{md}(\pi_T)\nu(\delta M R)\,a_0 .
$$

位点外的密度估计将 $\operatorname{vol}(\operatorname{codiff}(M))v_M\nu(\delta M R)$ 界为 $\zeta_{\widehat{\mathcal O}}(3o+5)\operatorname{vol}(\widehat{\mathcal O})^k$。由域次数与秩条件，理想 zeta 项至多 $1+2^{-n}$，抵消 $r_0$ 的分母。又 $\mathrm{md}(\pi_T)=N^{-f}$，而 $\prod_v\Phi_v(\beta)^{k-1}=N^{-f(k-1)}G$，其中 $G=(\prod_v(|\Phi_v(t)|^2-N^2))^{k-1}$。因此常数化为 $(1+b^{-6})|\mathcal C|c_*G$。让 $a_0$ 降到曲面积分，再用 $\Psi\le f_{\mathrm{target}}$，即得单侧不等式。 [数学证明 · 尾向量薄层的连续性与 Jacobian](/proof/notes?file=src%2FNew%2FFilling%2FStandardLevel.lean#l40-hyperbolicbasiseventually_mass_near_quadric_le) · [引用引理 · 理想 zeta 的上界](/proof/notes?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean#l111-idealzeta_intadeles_pow_le) · [Lean 源码 · 取极限与合并常数](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=148#L114)

[Lean 源码](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=148#L47)

## 用局部顶层核控制振幅块

### L156 Filling.IsFillingLevel.sum_blocks_le_topKernel

给定若干互异的 $(c_i,c_i',\bar n_i,\gamma_i)$，其中 $\gamma_i$ 属于顶层群，$h(z,\gamma_i z)=t$ 对所有 $i$ 相同。记 $A_i(p)$ 为相应 Weyl 参数的全局截断振幅，$Y_i=r^2\|\sum_p A_i(p)\|^2$。令 $G=(\prod_v(|\Phi_v(t)|^2-N^2))^{k-1}>0$。假设实位相关张量经 $\rho_p$ 缩放后的 Gram 矩阵 $R_0$ 与 $i$ 无关，且 $\rho_p\kappa_o(p,1)=r\sqrt G$。 [Lean 源码 · 振幅平方、共同 Gram 矩阵与头密度的条件](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=170#L150)

令 $C=K_T(g)$，$Q_C=|C\backslash Z|$，$\bar H$ 与 $\bar{\mathcal S}$ 为中间酉群与 Bessel 子群的有限约化像。以 $u_0$ 表示 $\mathcal U$ 的有限约化阶，则幺幂质量 $v=u_0^{-1}$，且 $|\bar{\mathcal S}|=|\bar H|u_0$。归一化给出 $\mu_{\mathcal H}(C)=|\bar H|^{-1}$，而按右陪集计数有 $M(Z)\le Q_C M(C)$。取 $D=|\bar{\mathcal S}|u_0$，于是

$$
\rho(Z)\le D\,\mu_{\mathcal H}(C)\,Q_C\,M(C)^2,
\qquad \mathrm{packetConst}=D|\mathcal C|c_*.
$$

[数学证明 · 整性和约化阶控制局部 Haar 体积](/proof/notes?file=src%2FNew%2FFilling%2FGlobalToLocal.lean) · [Lean 源码 · 将质量比化为陪集数与包常数](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=182#L171)

对每个 $i$，取 $x_i=(\gamma_i z)_{X_0}$，按 $(c_i,x_i)$ 分组。相对位置的逆 $\ell_i=(h_{c_i}^{-1}(\gamma_i)_{\mathrm{fin}}h_{c_i'})_T^{-1}$ 的轨道点正是该组的尾向量。它满足 $x_i^*x_i=(t\bar t-N^2)/N$；相对位置在 $T$ 外整，再用格基换基的整性得到 $c_i.\mathrm{out}^{-1}x_i$ 在 $T$ 外整。 [数学证明 · 顶层相对位置与尾向量公式](/proof/notes?file=src%2FNew%2FFilling%2FGlobalToLocal.lean#l159-termposition_floorgroup_spec) · [Lean 源码 · 按类与有理尾坐标分组](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=189#L183)

对每个 $i$ 以及 $C\backslash Z$ 的一个坐标 $a$，有唯一坐标 $b$ 使 $n_{i,T}^{-1}ab^{-1}\in C$，其中 $a,b$ 用所选代表。用 $(a,b)$ 作为顶层相关张量坐标。若同组的两个标签有相同坐标且 $\ell_i\ell_{i'}^{-1}\in C$，则两有理元之差 $\gamma_i^{-1}\gamma_{i'}$ 固定 $z$ 与原双曲对，因此属于 $\mathcal H$。局部主同余和 $T$ 外整性给出该差元的全局主层条件。列层自由性给出 $c_i'=c_{i'}'$ 且差元同时在 $\mathcal U$ 中，故差元为一。共同的 $(a,b)$ 再给出 $\bar n_i=\bar n_{i'}$，从原四元组的单射性推出 $i=i'$。于是同组的包标签满足局部能量下界所需的单射性。 [Lean 源码 · 检查尾向量、类与剩余矩阵的联合单射](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=223#L200)

将 $R_0$ 的二次型在每个坐标展开成 Gram 平方。局部展开公式给出 $\mathcal J(p,\ell_i)_{a,b}$ 乘实位相关张量等于 $\kappa_o(p,1)M(C)A_i(p)$。再乘 $\rho_p$ 并对 $p$ 求和，平方后每个坐标的贡献是 $G M(C)^2Y_i$。对一组的全部标签应用包能量下界，得到邻近轨道上能量至少为

$$
\mu_{\mathcal H}(C)Q_C M(C)^2G\sum_{i:(c_i,x_i)=z}Y_i
\ \ge\ \frac{\rho(Z)}D G\sum_{i:(c_i,x_i)=z}Y_i .
$$

[数学证明 · 有限位相关张量与全局振幅的展开](/proof/notes?file=src%2FNew%2FFilling%2FGlobalToLocal.lean#l302-isfillinglevelcorrelation_smul_eq_cosetamplitude) · [数学证明 · 包和的局部能量下界](/proof/notes?file=src%2FNew%2FFilling%2FTopFloor.lean#l474-integralplaceisstdleveleventually_sum_packets_le_energy) · [Lean 源码 · Gram 平方结合质量比](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=211#L200)

用上一节的单侧 Siegel 估计，把各组的下界之和乘 $\operatorname{vol}(L)$，界为 $(1+b^{-6})|\mathcal C|c_*G$ 乘局部能量积分。Gram 矩阵半正定，且所有末参数相同，所以能量积分由顶层核的非负组合 $\Re\sum_{p,q}(R_0)_{pq}K_{\rm top}(p,q)$ 控制。消去正数 $G,\rho(Z),\operatorname{vol}(L)$，得到振幅平方和的上界，系数为 $(1+b^{-6})\mathrm{packetConst}/(\rho(Z)\operatorname{vol}(L))$。 [数学证明 · 半正定核组合控制能量积分](/proof/notes?file=src%2FNew%2FFilling%2FTopFloor.lean#l561-integralplaceisstdlevellintegral_energy_le_topkernel) · [Lean 源码 · 应用 Siegel 上界并消去共同正因子](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=199#L185)

[Lean 源码](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=223#L156)

## 将有限位各层组成筛系统

### L235 Filling.IsFillingLevel.exists_finite_sieveSystem

令 $S_g$ 指定要固定框架向量的位点，取相应中间子群 $Z$。对 $j\le o$，令 $J_j(p,q)$ 为 $\mathrm{floorForm}(j,p,q;1)$ 除以 $\rho(Z)$。对 $j=o+1$，取顶层核，再除以 $\operatorname{vol}(L)\rho(Z)$，其中 $L$ 为紧开加法子群。$Z$ 包含所需剩余矩阵的局部点。顶层核的联合连续性给出 $J_{o+1}$ 的连续性。末参数相同时，核在公共积分区域内为 Hermitian，且对秩一半正定测试矩阵应用核的正性结论，得到所需核矩阵半正定。 [数学证明 · 固定向量的中间子群与体积节省](/proof/notes?file=src%2FNew%2FFilling%2FFixedLines.lean#l86-fillingisfillinglevelexists_intermediategroup_lines) · [Lean 源码 · 定义归一化各层并验证正性与连续性](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=261#L235)

若 $j<o$，逐层积分恒等式将 $J_{j+1}$ 在共同第 $j$ 项上的 Fourier 积分化为 $j$ 层加权形式，权为对应对角配对的加法字符。绝对可积由形式主界有限得到。频率零时，权为一，积分正好是 $J_j$。若 $j=o$，末参数 $c$ 只出现在顶层核的积分区域，而相关张量只依赖前 $o$ 个参数。写 $t(\ell)=h(z,\ell^{-1}z)$，把条件 $t(\ell)-c\in L$ 改用变量 $a=t(\ell)-c\in L$。由绝对可积可交换积分，得到顶层 Fourier 积分等于相应的 $o$ 层加权形式除以 $\rho(Z)$，再乘 $\operatorname{vol}(L)^{-1}\int_L \psi(-\xi a)\,da$。该均值的模至多一，在 $\xi=0$ 时等于一。 [引用引理 · 非顶层的逐层积分恒等式](/proof/notes?file=src%2FNew%2FRealPlace%2FLocalTheorem.lean#l310-gaugeintegral_floorform_succ) · [数学证明 · 顶层加权相关的展开](/proof/notes?file=src%2FNew%2FFilling%2FTopFloor.lean#l513-integralplaceisstdlevelfloorform_top_eq_integral) · [Lean 源码 · 对共同末参数换元并保留字符均值](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=280#L262)

对于非零单位频率，使用 $j$ 层有频率的形式上界。相邻头参数不等时也用该上界，频率取 $\xi=g^{-1}(p_i^{-1}-q_i^{-1})$。在两种情况下取形式的指数参数为 $k-n^7$、头权参数为 $n^6$。秩链保证 $10^{10}n^4\le n^6\le n^7\le k$。由 $\mathrm{md}(g)=g^{-2f}$、$g\le b^{23}$，得到

$$
(2/\mathrm{md}(g))^{n^6}
\le b^{(46f+1)n^6}\le b^{fn^9}.
$$

消去已归一化的 $\rho(Z)$，所余就是 $\sqrt{[\xi]}^{\,k-n^7}\operatorname{denomIndex}(\xi)^{-6}b^{fn^9}$ 乘两个头权，符合筛系统的频率及非对角条件。 [数学证明 · 带头权的频率估计](/proof/notes?file=src%2FNew%2FFilling%2FTopFloor.lean#l349-integralplaceisstdlevelenorm_floorform_le) · [Lean 源码 · 比较模数幂与 $b$ 的幂](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=264#L243)

最后，零层形式的模至多 $Q(Z)/v^2$，因为此时两个上方配对合成同一配对的模平方。除以 $\rho(Z)$ 后得到 $Q(Z)/(M(Z)M(C))$。固定向量的估计将它界为 $b^{-6k|S_g|}Q(K)/(M(K)M(C))$。对 $K$ 取底层主项上界的指数零，利用 $M(K)\le1+2^{-n}$ 以及整非单位体积至多一，得到 $Q(K)/(M(K)M(C))\le1+2^{-o}\le1+b^{-6}$。这验证了筛系统中所需的零层界。 [数学证明 · 底层相位积分的主项上界](/proof/notes?file=src%2FNew%2FFilling%2FTopFloor.lean#l387-integralplaceisstdlevelfloorzeroform_le_main_term) · [Lean 源码 · 零层界及固定向量带来的因子](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=293#L281)

[Lean 源码](/?file=src%2FNew%2FFilling%2FFiniteSystem.lean&view=source&end=293#L235)
