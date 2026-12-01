# 邻格、分裂层平移与配对求值的整性

记 $\mathcal O=\widehat{\mathcal O}_E$，星号表示共轭转置，横线表示 CM 共轭。这里的权平移是所有满足 $v_w(d_i x_i)\le1$ 的向量，其中只检查 $w\nmid n$ 的有限位点。证明的目标是把有限常数项写成邻格真空的平移和，同时控制清分母所需的整数，以及任意复数域自同构下的系数绝对值之和。 [权平移的定义](/proof/notes?file=src%2FNew%2FSeesaw%2FLatticeAndTorsionDefs.lean#l46-weightedtranslations) · [可容许求值的定义](#l67-isadmissibleeval)

## 权平移与奇长弦的格基

### L20 selfOrConj

对一个整有限 adele $\beta$，在左侧指标使用 $\beta$，右侧指标使用 $\bar\beta$。这个分配为正、反向的坐标提供彼此共轭的整性权。 [Lean 源码 · 按直和的两侧选取权](/?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean&view=source&end=20#L18)

### L22 mulVec_mem_weightedTranslations

设 $M$ 整，$y$ 属于权为 $d_i$ 的平移群。固定目标坐标 $j$ 和 $w\nmid n$。展开 $d'_j(w)(M^*y)_j(w)$，第 $i$ 项为 $d'_j(w)\overline{M_{ij}}(w)y_i(w)$。若 $M_{ij}(\bar w)=0$，该项为零。其余项由前提满足 $v_w(d'_j)=v_w(d_i)$，所以它的赋值为

$$
v_w(\overline{M_{ij}})\,v_w(d_i y_i)\le1 .
$$

项项整，有限和也整。因此 $M^*y$ 属于权为 $d'_j$ 的平移群。 [Lean 源码 · 利用非零矩阵项的权相等并逐项相加](/?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean&view=source&end=26#L22)

### L28 star_mem_weightedTranslations

设 $x$ 是权为 $d$ 的允许平移，$c\in\mathcal O$。固定 $w\nmid n$，则 $\bar w\nmid n$，因为 $n$ 是有理整数。故 $d_{f(i)}x_{f(i)}$ 在 $\bar w$ 整，共轭后在 $w$ 整。乘以 $c$ 保持整性，即

$$
\overline{d_{f(i)}}\,c\,\overline{x_{f(i)}}=c\overline{d_{f(i)}x_{f(i)}}
$$

在 $w$ 整。这给出重取指标并共轭后的权平移条件。 [Lean 源码 · 共轭、重取指标及乘以整元素](/?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean&view=source&end=30#L28)

### L32 inv_xFin_mulVec_mem_of_spansLattice

设弦长 $q$ 为奇数。记 $e$ 为次数零块的末坐标，$z$ 为弦的唯一中间坐标，$Y$ 的分级格基为 $G$。即原次数零块的其余坐标保持标准基，$e$ 的基列是 $e/\bar\pi+u z/(\bar\pi\pi)$，弦的每个基列是相应标准向量的 $u$ 倍。所给向量 $v$ 的末坐标为 $x_e$，中间坐标为 $u(\pi^{-1}x_e+c)$，其余弦坐标为零。取系数向量 $\xi$，其次数零块的普通系数为 $x_i$，末系数为 $\bar\pi x_e$，而弦上只在中间取系数 $c$。这些系数按前提都整。 [分级格的基矩阵与有限框架换基](/proof/notes?file=src%2FNew%2FSeesaw%2FLatticeAndTorsionDefs.lean#l16-gradedlatticebasis "从这组定义或引理的第一条中文小节开始")

末基列贡献 $x_e$ 到末坐标、$u\pi^{-1}x_e$ 到中间坐标；中间基列另贡献 $u c$。因此 $v=G\xi$。前提 $\mathrm{SpansLattice}$ 给出 $x_f=Gk$，$k$ 与 $k^{-1}$ 均为整矩阵，所以 $x_f^{-1}v=k^{-1}\xi$ 的各项整。 [Lean 源码 · 显式验证该整系数分解](/?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean&view=source&end=42#L32)

## 标准空间中的邻格

### L60 IsNeighbourVector

邻接向量 $x$ 的两个指定末坐标可以带分母，其余坐标全整。要求每个 $\bar\pi x_i$ 都整，并要求 $\delta c=c$。两末坐标分别除以 $\pi$ 后，模整有限 adele 等于 $c$ 和 $\bar\epsilon c$，其中 $\epsilon$ 为固定的范数负一元。 [Lean 源码 · 两个余类以及全部坐标的整性](/?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean&view=source&end=62#L58)

### L67 IsAdmissibleEval

这个条件要求存在一个共同标量 $C$。对每个与 $N$ 互素的 $n$，将带权平移后的真空送入 $L$，可写成 $C$ 倍配对平移和的有限组合。每对平移的坐标乘 $\bar\beta$ 后都在 $n$ 外为整，清分母参数取相应矩阵空间模 $(\beta)$ 的自然数基数。启用复端大小条件时，任意复数域自同构下系数绝对值之和至多为 $1$。 [Lean 源码 · 统一标量、双平移及可容许系数的量词](/?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean&view=source&end=72#L64)

### L81 exists_isAdmissibleEval_std

设 $N=\pi\bar\pi$，$\pi$ 在选定位点集 $P$ 上为局部素元，别处为单位。令 $\bar P$ 为共轭位点集，$j$ 为 $P$ 的幂等元，$p=\bar\pi$，$c_0$ 为源码中满足 $c_0\bar c_0=-1$ 的整单位。假设 $\delta\bar\delta=1$，$\delta$ 与 $\kappa_i\in\{1,\delta\}$ 在 $N$ 上方为 $1$。原始权 $d_i$ 在左块取 $\beta$，在右块取 $\bar\beta$，且 $\beta$ 在 $N$ 上方为单位。所需整性条件是 $d_i\kappa_i,\bar\beta\kappa_i\in\mathcal O$。把两侧的末标准向量记为 $e,e'$。 [分裂位点假设](#l60-isneighbourvector) · [范数为负一的整单位](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean#l186-star_normnegone_mul_self)

令 $\ell=c_0j$，$\rho=e+\bar\ell e'$，并取

$$
A=j(\pi-1)+\bar j(p^{-1}-1),\qquad
\gamma=1+A\rho\rho^* .
$$

由于 $j\bar j=0$，$\rho^*\rho=1$。$1+A$ 在 $P,\bar P$ 及其余位点分别为 $\pi,p^{-1},1$，所以 $(1+A)(1+\bar A)=1$。因此 $\gamma^*\gamma=1$。它固定所有其余标准列，也在 $P\cup\bar P$ 外为恒等矩阵。对列指标 $m$ 置

$$
b_m=A\pi^{-1}\bigl(\ell\,1_{m=e'}+\bar j\,1_{m=e}\bigr).
$$

$b_m$ 支撑在 $P\cup\bar P$，所以 $\delta b_m=b_m$。$\gamma$ 的普通行是标准行，且 $p\gamma=pI+(pA)\rho\rho^*$ 整。余下两条邻格同余是

$$
b_m-\pi^{-1}\gamma_{em}=-\vartheta\,1_{m=e},\qquad
\bar c_0 b_m-\pi^{-1}\gamma_{e'm}=-\vartheta\,1_{m=e'},\qquad
\vartheta=j+(1-j)\pi^{-1}\in\mathcal O .
$$

第一式代入 $\gamma_{em}=(1+A)1_{m=e}+A\ell\,1_{m=e'}$。第二式用 $\bar c_0\bar j=\bar\ell$ 和 $\bar c_0\ell=-j$。两式最终均用 $\pi^{-1}(1+Aj)=\vartheta$。因此 $(b_m,\gamma_{\cdot m})$ 是所需邻格向量。对角矩阵 $K=\operatorname{diag}(\kappa)$ 酉，在 $\gamma$ 的支撑处为单位矩阵，故二者可交换，所取酉矩阵是 $(K\gamma)\otimes I$。 [Lean 源码 · 造出秩一改动并验证邻格同余](/?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean&view=source&end=120#L85)

接着计算 $\gamma\otimes I$ 在 $\bar P$ 的盒指示函数上的作用。记 $\Gamma=\gamma\otimes I$，$\mathrm{Box}_{\bar P}$ 为在 $\bar P$ 各位点整的向量集。对每个剩余类族 $r\in((\mathbb Z/N)^P)^{X'}$，令 $R(r_i)$ 为在 $P$ 支撑的代表 $r_i/N$，置 $(n_r)_{\cdot i}=c_0\rho\,\overline{R(r_i)}$。写 $z=\Gamma x+n_r$。在 $\bar P$ 上，

$$
z_{ei}=p^{-1}x_{ei}+c_0\overline{R(r_i)},\qquad
z_{\cdot i}=x_{\cdot i}+\rho(z_{ei}-x_{ei}).
$$

在 $P$ 上有 $c_0\overline{z_{ei}}=c_0\pi^{-1}\overline{x_{ei}}-R(r_i)$。由剩余类分解引理，$z_{ei}$ 在 $\bar P$ 整当且仅当 $N c_0\pi^{-1}\overline{x_{ei}}$ 在 $P$ 整，且 $r_i$ 等于由该元素约化所得的唯一剩余类。由于 $N/\pi=p$ 在 $P$ 为单位，前一个条件就是 $x_{ei}$ 在 $\bar P$ 整。在此条件下，第二个向量公式表明 $z$ 整当且仅当 $x$ 在 $\bar P$ 整且 $r$ 取上述唯一值。于是

$$
1_{\mathrm{Box}_{\bar P}}(\Gamma^{-1}z)
=\sum_r 1_{\mathrm{Box}_{\bar P}}(z+n_r).
$$

Weil 作用对盒函数恰作上面的变量代换，另乘一个与向量无关的常数 $C_\gamma$。每个 $n_r$ 支撑在 $\bar P$，与共轭支撑不交，故其 Heisenberg 归一化相位为 $1$。由此，在 $\bar P$ 的投影后，$\omega(\Gamma)$ 等于 $C_\gamma$ 乘这些平移的有限和。 [引用引理 · 分裂位点的剩余类分解](/proof/notes?file=src%2FNew%2FSeesaw%2FNamesAtSplitLevel.lean#l467-issplitlevelexists_sub_residueovern_mem_iff) · [引用引理 · Weil 作用在盒函数上的变量代换](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNameWeilAction.lean#l194-space%CF%89_name_on) · [Lean 源码 · 指示函数恒等式及平移和](/?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean&view=source&end=139#L121)

现在设 $x$ 在 $n$ 外满足权 $d_i\kappa_i$，$n$ 与 $N$ 互素。令 $\Lambda=\mathcal O^{T\times X'}$，$K_T=K\otimes I$。对每个 $u\in\Lambda$，因为 $d_i\kappa_i$ 整，$K_T(x+u)$ 在 $n$ 外满足权 $d_i$。设

$$
I_K=[\Lambda:\Lambda\cap K_T^{-1}\Lambda],\qquad
D=|\mathcal O/(\beta)|^{|T|\,|X'|}.
$$

映射 $u\mapsto\bar u\bmod\beta$ 的核包含在 $\Lambda\cap K_T^{-1}\Lambda$ 中，因为 $\bar u=\beta v$ 蕴含 $K_Tu=K_T\bar\beta\bar v\in\Lambda$。故 $I_K$ 整除 $D$。应用移动真空的陪集平均，$\omega(K_T)\rho_f(x)\mathrm{vac}$ 可用平移 $\rho_f(y)\mathrm{vac}$ 作可容许组合，统一抽出 Weil 乘子 $\Delta_f(K_T)$ 后，系数分母为 $I_K$，乘以 $D$ 即在 $n$ 外整，任意复数域自同构下的系数绝对值之和至多 $1$。 [数学证明 · Weil 真空的陪集平均及系数界](/proof/notes?file=src%2FNew%2FSeesaw%2FMovedVacuumComb.lean#l12-isadmissiblecomb_weil_vacelem) · [Lean 源码 · 权条件与分母整除](/?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean&view=source&end=153#L140)

每个这样的 $y$ 在 $N$ 上方整，由 $\beta$ 的单位条件和 $n\perp N$ 得到。因此 $\rho_f(y)\mathrm{vac}$ 由 $\bar P$ 的真空投影固定，前面的平移和公式可以应用。把箭头的左块经共轭转置、乘 $c_0$ 后拆回第一个因子，右块直接作第二个因子。于是它们的初始平移都是 $\bar\beta$ 权的允许平移。$n_r$ 的左末坐标 $c_0\overline{R(r_i)}$ 变成 $-R(r_i)$，右末坐标变成 $-\overline{R(r_i)}$，恰好是 $\tau_N$ 的两种平移。拆回初始平移时出现一个有限阶相位，拆回 $n_r$ 时归一化相位为 $1$。应用张量映射的左逆后，生成元就是 $\tau_N$ 作用于两个平移真空的张量，乘统一常数 $\Delta_f(K_T)C_\gamma$。可容许组合的系数界保留，给出所求性质。 [引用引理 · 真空投影与整平移](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l149-spaceprojon_finheisop) · [引用引理 · 箭头乘积如何拆开平移](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoEdgesOnePair.lean#l123-finheisop_arrowproduct "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 辨认分裂层平移算子并取左逆](/?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean&view=source&end=160#L154)

[Lean 源码](/?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean&view=source&end=160#L81)

## 从标准邻格传到真实配对

### L167 isAdmissibleEval_finEval

设 $D$ 为两次相邻提升的配对，$\iota_0$ 为其次数零部分嵌入。假设 $\iota_0$ 在邻格坐标的非零项上保持权赋值，并且按陈述的左右缩放后把邻格向量送入 $V,V''$ 的有限格。取上一条中的 $K,\gamma,b$，令 $s$ 为翻转 $V$ 的框架因子，满足 $s(a/\bar a)=\bar c_0\delta$。有限框架的逆在两侧为 $\operatorname{diag}(s^{-1}x_V^{-1},x_{V''}^{-1})$。设 $M$ 每列由对偶双曲坐标 $0$、双曲坐标 $s u b_j$ 和剩余坐标 $\operatorname{diag}(s,1)K\gamma_{\cdot j}$ 拼成，$J$ 为 $V'$ 次数零标准块的包含矩阵。定义

$$
B_0=x_{V^-\oplus V''}^{-1}\iota_0 M,\qquad
B=B_0\otimes (J^{\mathsf T}x_{V'})^{\mathsf T}.
$$

按邻格入格前提，$B_0$ 整，其中左侧的附加因子正是 $s^{-1}$。由于中间弦长为偶数，$J^{\mathsf T}$ 取出的分级格基行构成标准坐标行。$V'$ 的有限框架与此格基只差整可逆换基，故 $J^{\mathsf T}x_{V'}$ 也整，进而 $B$ 整。 [Lean 源码 · 构造两个矩阵因子并验证整性](/?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean&view=source&end=191#L173)

按 $D$ 的分裂框架，上式 $B$ 正是 $I k+K_{\rm iso}c$，其中 $I$ 是保留框架，$K_{\rm iso}$ 是取零项的各向同性框架，$k=(K\gamma)\otimes I$，而 $c$ 是 $M$ 的双曲坐标给出的矩阵。将 $B$ 代入有限零项引理，得到某个固定 $C_0$ 和零或有限阶的系数 $\zeta(z)$，使

$$
\operatorname{zeroTermFin}_D(\rho_f(z)\mathrm{vac})
=\zeta(z)C_0\,\omega(k)\rho_f(B^*z)\mathrm{vac}_0 .
$$

求值定义还先施加沿 $T_{\rm fin}$ 的固定平移，其中 $T=(T_1^*,T_2)$ 是原两条弦的映射。由分级定义，$T J=0$，因为 $T_1^*,T_2$ 仅连接弦坐标。又 $V'$ 的次数零块在 Gram 矩阵中是单位块，因此 $(J^{\mathsf T}x_{V'})^*=x_{V'}^{-1}J$。展开有限坐标 $T_{\rm fin}=\operatorname{vec}(\alpha^{-1} x_{V^-\oplus V''}^{-1}T_f x_{V'})$，乘 $B^*$ 时右侧相乘后含 $T_f x_{V'}x_{V'}^{-1}J=T_fJ=0$。所以 $B^*T_{\rm fin}=0$，合并固定平移和输入平移只在上式改变有限阶相位。 [数学证明 · 有限零项把平移变为 $B^*z$](/proof/notes?file=src%2FNew%2FSeesaw%2FEdgePair.lean#l58-zerotermfin_finheisop_vacelem) · [引用引理 · 有限框架坐标公式](/proof/notes?file=src%2FLib%2FWeil%2FPeriods%2FBesselIntegral.lean#l37-spacefincoord_homatpoint) · [Lean 源码 · 分裂框架中的矩阵及弦平移相消](/?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean&view=source&end=204#L192)

最后检查 $B^*y$ 的权。$N$ 上方两类权均为单位。若 $w\nmid N$，则在 $\bar w$ 有 $b=0$、$\gamma=I$，故 $M$ 的第 $j$ 列只保留第 $j$ 个邻格坐标。它经 $\iota_0$ 的每个非零项按前提保留权赋值，而逆框架只在同一侧内部混合，保持左侧的 $\beta$ 权和右侧的 $\bar\beta$ 权。因而源、目标权在 $w$ 的赋值若不同，则相应的 $B$ 矩阵项在 $\bar w$ 为零。由加权转置引理，$B^*y$ 是标准空间中权 $d_j\kappa_j$ 的允许平移。故对上式应用标准邻格的可容许求值，再乘 $C_0$ 和两个有限阶或零的系数，给出统一常数 $C_0 C$，分母和大小条件保持。 [数学证明 · 加权转置的整性](/proof/notes?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean#l22-mulvec_mem_weightedtranslations) · [数学证明 · 有限阶相位保留可容许性](/proof/notes?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean#l48-isadmissiblecombsmul_of_eq_zero_or_isoffinorder) · [Lean 源码 · 检查权及合并系数](/?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean&view=source&end=215#L205)

[Lean 源码](/?file=src%2FNew%2FSeesaw%2FAdmissibleEvaluation.lean&view=source&end=215#L167)
