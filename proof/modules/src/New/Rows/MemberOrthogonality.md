# 被下降与一个 Hecke 算子消去的形式，其分块周期为零

### L35 descentsVanish_hypSum

设辅助对满足参数条件，扭转位点的驯角色非平凡，并且 $\Xi$ 被反射和、辅助 theta 下降与指定球面 Hecke 多项式消去。取 $\Xi$ 的共轭代数矩阵系数 $Y_u=\overline{\operatorname{algFormCoeff}(\langle u,\cdot\rangle,\Xi)}$。从最高权向量开始，辅助下降为零给出相应无穷位测试向量的消失。移动无穷位群作用，再用最高权向量的循环性，将这条等式扩展到所有 $u$。反射和引理把下降为零推广到有限数据在辅助模数支撑之外是真空的全部测试。[反射和怎样推广下降消失](/proof/notes?file=src%2FNew%2FSiegelWeil%2FAuxPairVanishing.lean#l59-auxpairdescentsvanish_of_reflectionsum) · [Lean 源码 · 最高权循环性与辅助下降](/?file=src%2FNew%2FRows%2FMemberOrthogonality.lean&view=source&end=53#L35)

现在在小侧添 $|N|$ 个双曲平面。所选分裂位点在层外，矩阵系数在该处球面。将 Hecke 多项式的作用传到标量矩阵系数，取共轭时也共轭多项式的参数。检验值的模为 $(q^{r/2}q^{n-r-1})^{-1}$。由 $2r+2|N|+3<n$，可应用添平面定理，故对角色 $a\upsilon^{|N|}$ 的下降在辅助位点及其共轭之外是真空的全部测试上为零。 [添双曲平面后下降消失的证明](/proof/notes?file=src%2FNew%2FSiegelWeil%2FDescentsVanishPlanes.lean#l49-descentsvanish_add_planes) · [Lean 源码 · Hecke 条件传到标量矩阵系数](/?file=src%2FNew%2FRows%2FMemberOrthogonality.lean&view=source&end=47#L39)

### L62 stdClassSum_period_eq_zero

给定分块 $n=N\sqcup l$，用指定剩余列和行的点形式测试 $\Xi$。指定行都在 $N$ 块，核的模数支撑包含于辅助位点集中，位移 $x$ 只支撑在选定的位点及其共轭处。记点形式的有限位移为 $xA$，其中 $A$ 来自将剩余列和行归入标准位置的紧群提升。假设系数映射 $C$ 共轭线性，且在 $l$ 块的无穷位酉群下等变。展开点形式的内积，得到由核坐标和 $\Xi$ 在该点的 Gram 配对组成的函数 $f(h)$。 [点形式如何求值](/proof/notes?file=src%2FNew%2FRows%2FMemberKernels.lean#l186-inner_pointform) · [Lean 源码 · 分块、点形式与系数等变的假设](/?file=src%2FNew%2FRows%2FMemberOrthogonality.lean&view=source&end=71#L57)

选一个 $N$ 块真空的 Heisenberg 平移 $v$，使其在固定 $(g,h_1)$ 的 theta 值非零。存在性来自真空经 Weil 作用后非零，且实向量上的求值能检测该数据。对 $l$ 块每个 Weyl 基多项式，将其核数据与 $v$ 作外积，得到整个大空间的 theta 函数。乘相应的共轭矩阵系数并对基指标求和，得到连续有理不变函数 $F$。在分块子群上，theta 外积公式将第一块的非零 theta 值提出。$C$ 的无穷位等变性把第二块的作用移入基系数，剩下的正是 $\overline{f(h)}$。[Lean 源码 · 选择非零真空并比较分块求值](/?file=src%2FNew%2FRows%2FMemberOrthogonality.lean&view=source&end=95#L72)

在层外，外积的有限数据仍是真空，且位移 $xA$ 避开这些位点，所以 $F$ 有相应的紧层不变性。将 $F$ 对双曲空间的下降展开，外积公式把每项化为 L35 的添平面下降，经同一有限位移后仍为零。分块周期消失定理遂给 $F$ 沿 $l$ 块的积分为零，由非零的第一块因子得到 $\int\overline{f(h)}\,dh=0$。指定的层 $K$ 固定有限数据，且其共轭作用保持点形式的剩余列；在扭转位点，固定行属于另一块，故角色因子也相容。这给 $f$ 的 $K$ 不变性，可将积分改为正的层体积乘类和。由此 $\mathrm{stdClassSum}_K f=0$。[分块周期消失定理](/proof/notes?file=src%2FLib%2FShimura%2FComplexTheta%2FPeriodVanishing.lean#l26-period_eq_zero) · [Lean 源码 · 添平面下降、层不变性与类和](/?file=src%2FNew%2FRows%2FMemberOrthogonality.lean&view=source&end=120#L96)

[Lean 源码](/?file=src%2FNew%2FRows%2FMemberOrthogonality.lean&view=source&end=120#L62)

### L126 DividedSplitting.stdClassSum_inner_productForm_eq_zero

设 $\varpi\ne0$ 且 $M^2=(\varpi)$。把前一引理中的位移取为粘合格的 $\gamma_L$。给定第一块的分量 $x$，其点形式在 $\operatorname{diag}(x,h)\gamma_L$ 处求值。系数映射将固定正权向量与 $\bar\eta$ 作 Cartan 乘积，由分块 Weyl 变换律和两块的列高条件，它对 $\eta$ 共轭线性并满足第二块的等变性。指定行在 $N$ 块。小侧主同余层的分块扩充模 $M^2$ 为单位，因而固定核数据。按 $\gamma_L$ 共轭后仍整，并在每个选定位点约化成单位矩阵，故固定剩余列。应用 L62，沿小侧主同余层的配对类和为零。 [Cartan 点形式的定义](/proof/notes?file=src%2FNew%2FRows%2FGluedFormTheta.lean#l246-dividedsplittingproductform) · [粘合格共轭后的约化公式](/proof/notes?file=src%2FNew%2FRows%2FGluedFormTheta.lean#l172-dividedlatticereduceat_conj_eq_one) · [Lean 源码 · 验证 Cartan 等变和主同余层共轭](/?file=src%2FNew%2FRows%2FMemberOrthogonality.lean&view=source&end=138#L122)
