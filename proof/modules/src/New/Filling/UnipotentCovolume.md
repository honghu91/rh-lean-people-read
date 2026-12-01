# 类幺幂群的基本域与共体积

设 $\mathcal U_\infty$ 是各无穷位幺幂群的乘积，$\Gamma_c$ 是 $\mathcal U_c(g)$ 在其中的有理像。要计算其共体积，并证明它不随列类 $c$ 改变。记 $\varrho=o$，$f$ 为无穷位数，$V_{\mathcal O}=\operatorname{vol}(\widehat{\mathcal O}_E)$，$B_c$ 为类格基，$D_E$ 为 $E$ 的判别式。 [共体积等式](#l24-fillinglintegral_classcutoff_eq_unipcovolume)

## 分层坐标和体积

### L24 Filling.lintegral_classCutoff_eq_unipCovolume

在第 $a<o$ 行 $e_a$ 上，取复坐标的列集 $J_a$，它含 $e_b,e_b^*$（$b>a$）和整个中间块 $X_0\oplus Ez$。再取 $(e_a,e_a^*)$ 项的虚部作为一个实坐标。所有这些坐标合在一起区分幺幂元素，而其 Lebesgue 乘积测度正是该群 Haar 测度的推前。因此只需求出这些坐标的基本盒。 [自由矩阵项和虚部坐标](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean#l68-freeentries "从这组定义或引理的第一条中文小节开始") · [引用引理 · 自由坐标送 Haar 测度到 Lebesgue 测度](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBessel%2FRealMeasures.lean#l197-measurepreserving_freeentries_besselhaar) · [Lean 源码 · 把位点与层的坐标重排](/?file=src%2FNew%2FFilling%2FUnipotentCovolume.lean&view=source&end=58#L49)

设 $s_{v,a}$ 为 $e_a$ 的无穷框架尺度，$s_{v,j}$ 为一般列的尺度。按 $a$ 从大到小处理，每行先复坐标、再虚部。该复坐标的有理平移格由向量 $l$ 给出，其中 $l$ 仅支撑于 $J_a$，且行向量 $l^{\mathsf T}B_c$ 整。相应无穷平移为 $(g s_{v,j}\Phi_v(l_j)/s_{v,a})_{v,j}$。虚部的平移格由反自伴整数 $z_0$ 给出，平移为 $(g\operatorname{Im}\Phi_v(z_0)/s_{v,a}^2)_v$。每种允许平移都可用有理 Eichler 元实现。它在此前的层和本行已经处理的坐标上为单位，这由其自由行的显式公式给出。 [引用引理 · 有理 Eichler 元实现指定自由行](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l252-fillingexists_eichler_classunip) · [Lean 源码 · 为两种平移分别构造有理幺幂元](/?file=src%2FNew%2FFilling%2FUnipotentCovolume.lean&view=source&end=66#L59)

反过来，若一个有理幺幂元 $\gamma$ 在此前坐标上均为单位，则当前层的右乘只产生上述加法平移。可以从幺幂矩阵的分块看出这一点。按 $A,X_0\oplus Ez,A^*$ 排列，左上块为上单位三角 $P$，右下块为 $(P^{-1})^*$。已处理的行在左上块为单位行，在通向中间块的方向为零。对已处理的对偶列，酉等式使右下块成为单位列、从中间块进入该列的项为零，并使对应的右上子块反自伴。其严格上三角自由项和对角虚部已归零，所以该子块全为零。在当前虚部阶段同样计算，只有本行的对角虚部仍可移动。因此对当前选取的列，$(x-I)(\gamma-I)$ 的第 $a$ 行为零，右乘的当前坐标就是两个坐标相加。 [Lean 源码 · 依据更前的自由项及酉等式消去乘积交叉项](/?file=src%2FNew%2FFilling%2FUnipotentCovolume.lean&view=source&end=84#L72)

主层条件给出 $g^{-1}B_c^{-1}(\gamma-I)B_c$ 整。由于 $B_c$ 在 $e_a$ 的外侧块为恒等，这在第 $a$ 行给出 $g^{-1}(\gamma-I)_{a,\cdot}B_c$ 整。取 $J_a$ 的项正是上述复平移的整性条件。在虚部阶段，对应有理元素除以 $g$ 后整，而且酉等式使它反自伴，所以虚部平移也属于所列的反自伴格。由分层基本盒引理，取每种平移格的严格基本域并求积，便得到 $\Gamma_c$ 右作用的严格基本域。取逆给出左作用的基本域，Haar 测度不变。 [Lean 源码 · 从主层条件读出两个平移格](/?file=src%2FNew%2FFilling%2FUnipotentCovolume.lean&view=source&end=92#L67) · [数学证明 · 分层坐标的严格基本盒](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FFundamentalDomains.lean#l42-fillingexistsunique_mul_mem_box)

令 $d_a=|J_a|=k+1+2(o-a-1)$，则 $d=\sum_{a<o} d_a=o(k+o)$。复平移整性所用的矩阵 $M_a$ 是 $B_c$ 在 $J_a$ 的方块转置。该列集含整个非恒等中间块，故 $\det M_a=\det B_c$。类代表的行列式与其共轭的积为 $1$，而广义指数乘法性、共轭不变性及正性迫使该行列式的广义指数为 $1$。格基的特殊列贡献 $\bar\pi^{-1}$ 的因子。由 $\pi\bar\pi=N$，再次用共轭不变性及正性，得 $\mathrm{genIndex}(\det M_a)=N^{-f}$，与 $c$ 无关。 [Lean 源码 · 计算类格基和每层子块的行列式指数](/?file=src%2FNew%2FFilling%2FUnipotentCovolume.lean&view=source&end=43#L29)

复平移基本域的体积由阿代尔格公式给出。对每个 $v$，$J_a$ 中双曲对的尺度互为倒数，$X_0$ 的尺度为 $1$，余下 $z$ 的尺度平方为 $1/N$。所以 $\prod_{j\in J_a}|s_{v,j}|^2=1/N$，各位点相乘正好抵消 $1/\mathrm{genIndex}(\det M_a)=N^f$。因此第 $a$ 行两种基本域的体积为

$$
\operatorname{vol}(F_a)=
\frac{g^{2fd_a}}{V_{\mathcal O}^{d_a}}
\prod_v |s_{v,a}|^{-2d_a},\qquad
\operatorname{vol}(F'_a)=|D_E|^{1/4}\prod_v\frac{g}{|s_{v,a}|^2}.
$$

[数学证明 · 阿代尔格的基本域体积](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FFundamentalDomains.lean#l18-exists_fundamental_domain_classlattice) · [数学证明 · 反自伴整数格的基本域体积](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FFundamentalDomains.lean#l56-fillingexists_fundamental_domain_im_skew) · [Lean 源码 · 对每一行选择相应的基本域](/?file=src%2FNew%2FFilling%2FUnipotentCovolume.lean&view=source&end=48#L44)

最后乘所有 $a<o$ 的体积。尺度项的指数为 $d_a+1=k+2(o-a)$。若把 $a=o$ 的项也乘入，额外因子为 $N^{-fk}$，因为此处是 $z$ 的尺度平方 $1/N$。所以 $a<o$ 的尺度乘积等于 $N^{fk}\mathrm{frameScaleProd}$。于是基本盒的体积为

$$
\frac{(g^{2d+o}/N^k)^f}{V_{\mathcal O}^{d}}
\frac{|D_E|^{o/4}}{\mathrm{frameScaleProd}},
$$

这正是 $\mathrm{unipCovolume}$。有理幺幂群到无穷位乘积的映射单射，因为域嵌入单射。将 $\int_{\mathcal U_\infty}\beta_c(u y)\,du$ 展开为左基本域各平移上的积分。用 Haar 不变性把它们拉回左基本域，再由非负性把求和移入积分。每条有理轨道上的 $\beta_c$ 之和为 $1$，故积分等于基本域的体积，与 $y$ 无关。 [截断在有理轨道上的和为一](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l507-fillingtsum_classcutoff_eq_one) · [Lean 源码 · 用轨道截断和化为基本盒体积并整理尺度乘积](/?file=src%2FNew%2FFilling%2FUnipotentCovolume.lean&view=source&end=107#L93)

[Lean 源码](/?file=src%2FNew%2FFilling%2FUnipotentCovolume.lean&view=source&end=107#L24)
