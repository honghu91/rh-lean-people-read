# 三类基本域的存在与体积

阿代尔格的无穷坐标、逐层幺幂坐标以及反自伴整数都需要有唯一代表的基本域。这里的体积归一与阿代尔格点平均相容。 [三个基本域引理所在模块](#l18-exists_fundamental_domain_classlattice)

## 阿代尔格与分层坐标

### L18 exists_fundamental_domain_classLattice

设 $m\in\mathrm{GL}_n(\mathbb A_f)$，$t_{j,v}$ 都非零。令 $L_{\rm rat}=\{\xi\in E^n:m\xi_f\in\mathcal O^n\}$，其无穷像用 $t_{j,v}$ 逐项缩放得到 $L_\infty$。可用一个正整数同时清去 $m,m^{-1}$ 的有限分母，所以 $L_{\rm rat}$ 夹在标准整数格的两个有理倍数之间。无穷嵌入及非零坐标缩放给出一个满格 $L_\infty$。取一组实基的半开平行多面体 $F$，每个点都有唯一的 $L_\infty$ 平移代表落在 $F$ 内。 [Lean 源码 · 用整数格基取可测严格基本域](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FFundamentalDomains.lean&view=source&end=37#L35)

设 $C$ 在无穷端为对角矩阵 $\operatorname{diag}(t_{j,v})$，在有限端为 $m$。对任意阿代尔点 $x$，条件 $m(\xi_f+x_f)$ 整先选出一个 $L_{\rm rat}$ 的有理仿射陪集。这个陪集非空，因为有理点在有限阿代尔中稠密，而有限条件是非空开陪集。候选 $\xi$ 的 $C(\xi+x)$ 的无穷分量于是遍历一个 $L_\infty$ 的陪集，恰有一个属于 $F$。所以对盒 $F\times\mathcal O^n$ 应用格点平均，取逆框架 $C^{-1}$，得到

$$
|\det C^{-1}|_{\mathbb A}\operatorname{vol}(F)\operatorname{vol}(\mathcal O)^n=1 .
$$

有限行列式模数为 $\mathrm{genIndex}(\det m)^{-1}$，无穷端为 $\prod_v|\prod_j t_{j,v}|^2$。由此得到

$$
\operatorname{vol}(F)
=\frac{\prod_v|\prod_j t_{j,v}|^2}
{\mathrm{genIndex}(\det m)\operatorname{vol}(\mathcal O)^n}.
$$

[数学证明 · 平移格点数的平均公式](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean#l27-lintegral_encard_rat_points) · [Lean 源码 · 有限剩余类与无穷唯一代表给出计数为一](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FFundamentalDomains.lean&view=source&end=35#L18)

[Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FFundamentalDomains.lean&view=source&end=37#L18)

### L42 Filling.existsUnique_mul_mem_box

设有限族坐标 $c_i:G\to V_i$ 合起来能区分群元素，每个坐标有自然数级别 $\deg i$。对子群 $\Gamma$ 中的 $\gamma$，如果它在更低级别的坐标等于单位元的坐标，则右乘它会把第 $i$ 个坐标加上 $c_i(\gamma)\in L_i$。对 $\gamma=1$ 用这一条件，得 $c_i(1)=0$。还假设 $L_i$ 中每个平移可由某个 $\gamma$ 实现，且其余同级或更低级坐标为零。给定各 $L_i$ 的严格基本域 $F_i$。 [Lean 源码 · 分层坐标与可实现平移的假设](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FFundamentalDomains.lean&view=source&end=46#L39)

按级别从低到高处理坐标。对当前坐标，先选唯一的 $L_i$ 平移使其进入 $F_i$，再用实现该平移的子群元素右乘。其余已处理坐标不变，因为该元素在相应所有更低以及同级坐标上为零。有限次处理后，得到 $x\gamma$ 的所有坐标均在目标盒内。 [Lean 源码 · 按级别依次将各坐标移入基本域](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FFundamentalDomains.lean&view=source&end=51#L49)

若 $\gamma,\gamma'$ 都可用，令 $\delta=\gamma^{-1}\gamma'$。由低到高归纳，假设 $\delta$ 的更低级坐标全为零，则 $c_i(x\gamma')=c_i(\delta)+c_i(x\gamma)$，且 $c_i(\delta)\in L_i$。两边都在 $F_i$，严格基本域的唯一性迫使 $c_i(\delta)=0$。全部坐标为零后，整体单射给出 $\delta=1$，故 $\gamma=\gamma'$。 [Lean 源码 · 用每级平移唯一性证明群代表唯一](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FFundamentalDomains.lean&view=source&end=49#L46)

[Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FFundamentalDomains.lean&view=source&end=51#L42)

## 反自伴整数的实格

### L56 Filling.exists_fundamental_domain_im_skew

设 $E$ 稳定不分歧，即含有本原 $5040$ 次单位根。由此取整单位 $\epsilon$ 满足 $\epsilon^2=-1$、$\bar\epsilon=-\epsilon$。反自伴整数恰是 $\epsilon\mathcal O_{E^+}$，因为除以单位 $\epsilon$ 后仍整，而且共轭固定。在每个选定复嵌入下 $\Phi_v(\epsilon)=\pm i$。所以 $s\mapsto(t_v\operatorname{Im}\Phi_v(s))_v$ 相当于嵌入实子域的整数格，再作对角缩放，每个缩放因子的绝对值为 $|t_v|$。 [由稳定不分歧条件构造整单位](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l235-stablyunramexists_i_c%E2%82%80) · [Lean 源码 · 用平方为负一的整单位识别反自伴整格](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FFundamentalDomains.lean&view=source&end=68#L53)

实子域的整数格有共体积 $\sqrt{|D_{E^+}|}$，且 $|D_E|=|D_{E^+}|^2$。因此缩放后基本域的体积为 $(\prod_v|t_v|)|D_E|^{1/4}$。因为每个 $t_v$ 非零，缩放是可逆线性变换，严格基本域的平移存在性与唯一性一并传递。 [Lean 源码 · 用判别式体积及对角换元计算基本域](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FFundamentalDomains.lean&view=source&end=74#L69)

[Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FFundamentalDomains.lean&view=source&end=74#L56)
