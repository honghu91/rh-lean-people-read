# 平移后的 Weil 真空是可容许有限平均

## 从格指数给出平均系数

### L12 isAdmissibleComb_weil_vacElem

写 $\Lambda=\widehat{\mathcal O}_E^n$，$g$ 是有限阿代尔酉矩阵，$\Delta=\Delta_f(g)$，并设 $cC=\Delta$。取

$$
I=[\Lambda:\Lambda\cap g^{-1}\Lambda]=|\Delta|^2 .
$$

$I$ 是正整数。Weil 真空公式将 $\omega(g)\mathrm{vac}$ 表为 $\Delta/I$ 乘 $\rho_f(gy)\mathrm{vac}$ 的和，$y$ 取上述格交在 $\Lambda$ 中的各陪集代表。 [数学证明 · 格交指数等于乘子的模平方](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FFiniteMultiplier.lean#l181-norm_finmultiplier_sq) · [引用引理 · 真空的陪集和公式](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l215-spaceomega_vacelem_sum) · [Lean 源码 · 用指数非零取得有限陪集集](/?file=src%2FNew%2FSeesaw%2FMovedVacuumComb.lean&view=source&end=18#L12)

对平移后的 $\omega(g)\rho_f(x)\mathrm{vac}$，先用等变性将平移改为在 $\omega(g)\mathrm{vac}$ 外作用的 $\rho_f(gx)$。将它与各 $\rho_f(gy)$ 相乘，得有限阶相位 $\zeta_y$ 乘 $\rho_f(g(x+y))$。由假设，所有 $g(x+y)$ 都在允许集合 $A$ 中。又 $\Delta/I=cC/I$，所以每项可看成系数 $c/I$ 乘带相位的生成元 $C\rho_f(g(x+y))\mathrm{vac}$。 [引用引理 · Weil 作用与 Heisenberg 平移的等变性](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l61-spaceomega_finheisop) · [引用引理 · 平移相乘只差有限阶相位](/proof/notes?file=src%2FLib%2FWeil%2FConstruction%2FProjections.lean#l29-spacerho_finvec "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 展开平移的真空和并确定每一项的指标](/?file=src%2FNew%2FSeesaw%2FMovedVacuumComb.lean&view=source&end=22#L19)

假设给出 $d c/I$ 在 $q$ 外整，因此可用分母参数 $d$。若条件 $p$ 成立，则对每个复自同构 $\sigma$，$|\sigma(c)|\le1$，而 $\sigma$ 固定整数 $I$，且每个 $\sigma(\zeta_y)$ 的模是 $1$。故对 $I$ 个陪集求和，系数绝对值之和至多 $I|\sigma(c)|/I\le1$。若不同陪集的指标重合，按指标合并不会增大这个总和，且整性在加法下保持。因此这是大小参数为 $1$ 的可容许组合。 [数学证明 · 合并同指标及有限阶相位的替换](/proof/notes?file=src%2FNew%2FSeesaw%2FAdmissibleComb.lean#l52-isadmissiblecombof_eq_isoffinorder_smul) · [Lean 源码 · 验证分母、大小和相位替换](/?file=src%2FNew%2FSeesaw%2FMovedVacuumComb.lean&view=source&end=22#L19)

[Lean 源码](/?file=src%2FNew%2FSeesaw%2FMovedVacuumComb.lean&view=source&end=22#L12)
