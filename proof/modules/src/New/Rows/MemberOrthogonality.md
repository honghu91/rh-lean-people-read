# 被下降与一个 Hecke 算子消去的形式，其分块周期为零

### L35 descentsVanish_hypSum

设辅助对满足参数条件，扭转位点的驯角色非平凡，并且 $\Xi$ 被反射和、辅助 theta 下降与指定球面 Hecke 多项式消去。取 $\Xi$ 的共轭代数矩阵系数 $Y_u=\overline{\operatorname{algFormCoeff}(\langle u,\cdot\rangle,\Xi)}$。从最高权向量开始，辅助下降为零给出相应无穷位测试向量的消失。移动无穷位群作用，再用最高权向量的循环性，将这条等式扩展到所有 $u$。反射和引理把下降为零推广到有限数据在辅助模数支撑之外是真空的全部测试。[反射和怎样推广下降消失](/proof/notes?file=src%2FNew%2FSiegelWeil%2FAuxPairVanishing.lean#l59-auxpairdescentsvanish_of_reflectionsum) · [Lean 源码 · 最高权循环性与辅助下降](/?file=src%2FNew%2FRows%2FMemberOrthogonality.lean&view=source&end=53#L35)

现在在小侧添 $|N|$ 个双曲平面。给定的分裂位点在层外，矩阵系数仍在该位点球面。将 Hecke 多项式作用移到标量矩阵系数，并在共轭时相应共轭参数。测试值的模正是添平面定理所需的 $(q^{r/2}q^{n-r-1})^{-1}$。由 $2r+2|N|+3<n$，可应用该定理，所以添平面后对角色 $a\upsilon^{|N|}$ 的下降仍全部为零。[添双曲平面后下降消失的证明](/proof/notes?file=src%2FNew%2FSiegelWeil%2FDescentsVanishPlanes.lean#l49-descentsvanish_add_planes) · [Lean 源码 · Hecke 条件传到标量矩阵系数](/?file=src%2FNew%2FRows%2FMemberOrthogonality.lean&view=source&end=47#L39)

### L62 stdClassSum_period_eq_zero

给定分块 $n=N\sqcup l$，以带指定剩余列和行的点形式测试 $\Xi$。记该点的有限位移为 $xA$，其中 $A$ 是为点形式选出的紧群提升。假设系数映射 $C$ 在 $l$ 块的无穷位酉群下等变。展开点形式内积后，得到一个由核坐标与 $\Xi$ 在该点的 Gram 配对组成的函数 $f(h)$。[点形式如何求值](/proof/notes?file=src%2FNew%2FRows%2FMemberKernels.lean#l186-inner_pointform) · [Lean 源码 · 分块、点形式与系数等变的假设](/?file=src%2FNew%2FRows%2FMemberOrthogonality.lean&view=source&end=71#L57)

选一个 $N$ 块真空的 Heisenberg 平移 $v$，使其在固定 $(g,h_1)$ 的 theta 值非零。存在性来自真空经 Weil 作用后非零，且实向量上的求值能检测该数据。对 $l$ 块每个 Weyl 基多项式，将其核数据与 $v$ 作外积，得到整个大空间的 theta 函数。乘相应的共轭矩阵系数并对基指标求和，得到连续有理不变函数 $F$。在分块子群上，theta 外积公式将第一块的非零 theta 值提出。$C$ 的无穷位等变性把第二块的作用移入基系数，剩下的正是 $\overline{f(h)}$。[Lean 源码 · 选择非零真空并比较分块求值](/?file=src%2FNew%2FRows%2FMemberOrthogonality.lean&view=source&end=95#L72)

在层外，外积的有限数据仍是真空，且位移 $xA$ 避开这些位点，所以 $F$ 有相应的紧层不变性。将 $F$ 对双曲空间的下降展开，外积公式把每项化为 L35 的添平面下降，经同一有限位移后仍为零。分块周期消失定理遂给 $F$ 沿 $l$ 块的积分为零，由非零的第一块因子得到 $\int\overline{f(h)}\,dh=0$。指定的层 $K$ 固定有限数据，且其共轭作用保持点形式的剩余列；在扭转位点，固定行属于另一块，故角色因子也相容。这给 $f$ 的 $K$ 不变性，可将积分改为正的层体积乘类和。由此 $\mathrm{stdClassSum}_K f=0$。[分块周期消失定理](/proof/notes?file=src%2FLib%2FShimura%2FComplexTheta%2FPeriodVanishing.lean#l26-period_eq_zero) · [Lean 源码 · 添平面下降、层不变性与类和](/?file=src%2FNew%2FRows%2FMemberOrthogonality.lean&view=source&end=120#L96)

[Lean 源码](/?file=src%2FNew%2FRows%2FMemberOrthogonality.lean&view=source&end=120#L62)

### L126 DividedSplitting.stdClassSum_inner_productForm_eq_zero

现在用粘合点 $x=\gamma_L$，取系数映射为将固定正权向量与 $\bar\eta$ 作 Cartan 乘积。该映射对 $\eta$ 共轭线性；由分块 Weyl 变换律和两块的列高条件，它满足 L62 的 $l$ 块等变性。点形式的指定行在 $N$ 块。若 $k$ 在 $l$ 块的主同余层，其块扩充模 $M^2$ 为单位，因而固定核数据；经 $\gamma_L$ 共轭仍整，且模每个所选位点为单位，所以固定点形式的剩余列。L62 的全部条件满足，故沿小侧层对这些 Cartan 点形式的配对求和为零。[Lean 源码 · 验证 Cartan 等变和主同余层共轭](/?file=src%2FNew%2FRows%2FMemberOrthogonality.lean&view=source&end=138#L122)
