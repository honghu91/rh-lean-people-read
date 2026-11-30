# 在二次代数中表成两平方之和

### L14 exists_sq_add_sq_quadraticAlgebra

设 $E$ 是带 CM 型且满足稳定非分歧条件的数域，$F=E^+$ 是其最大实子域。取 $p,q,B\in F$，其中 $p$ 全正。设 $S$ 为 $E$ 的有限位点的一个集合，$T=S\cup\bar S$。假设 $p$ 在 $S$ 外是局部单位，$q$ 在 $T$ 上是局部单位。令 $\mu=qp-B^2$。要证明 $p$ 在二次代数 $F[J]/(J^2-\mu)$ 中是两个平方的和。 [稳定非分歧条件](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l231-stablyunram)

先在任意数域 $M$ 中证明相应结论，设 $\iota:F\hookrightarrow M$，且有 $m\in M$ 满足 $m^2=\iota(\mu)$。以下在 $M$ 中使用同一个字母表示经 $\iota$ 送入的 $p,q,B$。若 $r^2=-1$ 在 $M$ 中有解，则

$$
p=(p+1/4)^2+\bigl((p-1/4)/r\bigr)^2 .
$$

否则 $M[I]/(I^2+1)$ 是循环二次扩张，范数为 $a+bI\mapsto a^2+b^2$。$p$ 非零，且在 $M$ 中仍全正，因为 $M$ 的每个实嵌入限制到 $F$ 后仍是实嵌入。为用 Hasse 范数定理，只需对每个有限位点 $w$ 证明 $p$ 在 $M_w$ 中属于整体范数值的闭包。 [Hasse 范数定理的闭包形式](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FNormTheorems.lean#l46-hasse_norm)

在 $E$ 的有限阿代尔中令 $t_w=q^{-1}$ 于 $w\in T$，而在其余位点取 $t_w=p$，这里各值通过相应的嵌入解释。若 $T$ 为空，仅用第二种取值。这个有限阿代尔由 $p+(q^{-1}-p)e_T$ 给出，其中 $e_T$ 是 $T$ 的指标元。它由共轭固定，且逐处为单位。由整阿代尔的范数引理，有 $y\in\widehat{\mathcal O}_E^\times$ 使 $t=y\bar y$。 [有限阿代尔的指标元](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleIdempotent.lean#l31-idem) · [共轭不变的单位是整范数](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean#l91-exists_norm_eq_ô)

固定 $M$ 的一个有限位点 $w$，令 $v$ 为其在 $F$ 上的限制，并选取 $E$ 中位于 $v$ 上的一个位点 $u$。把阿代尔范数 $N_{E/F}(y)$ 嵌入 $E$ 的有限阿代尔后得到 $y\bar y$，其在 $u$ 处的分量为 $t_u$。故由 $F_v\hookrightarrow E_u$ 的单射性，这个范数在 $v$ 处等于 $q^{-1}$ 或 $p$，分别对应 $u\in T$ 或 $u\notin T$。在 $F_v$ 中，它属于整体范数 $N_{E/F}(x)$ 的值域闭包。 [CM 扩张的阿代尔范数](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FCMNorms.lean#l18-finadeleincl_adelenorm_eq_mul_star) · [有限位点上的范数值域闭包](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean#l185-adelenorm_mem_closure)

选 $i\in E$ 满足 $i^2=-1$、$\bar i=-i$。对 $x\in E$ 记 $T_0(x)=\operatorname{Tr}_{E/F}(x)/2$，则

$$
N_{E/F}(x)=T_0(x)^2+T_0(ix)^2 .
$$

这由 $T_0(x)=(x+\bar x)/2$ 与 $T_0(ix)=i(x-\bar x)/2$ 展开即得。因而通过 $F_v\to M_w$ 的连续映射，上一步的值落在 $M_w$ 中由 $M$ 的两平方和形成的闭包。若 $u\notin T$，该值已是 $p$。若 $u\in T$，该值为 $q^{-1}$，再乘整体范数 $B^2+m^2=qp$，便得到 $p$。乘以固定整体范数保持范数值域的闭包，因为范数可乘且乘法连续。固定的 $w$ 任意，故 Hasse 范数定理给 $p$ 在 $M$ 中为两平方和。 [稳定非分歧域中的平方根 $i$](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l235-stablyunramexists_i_c%E2%82%80) · [迹与范数的共轭公式](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FRationalPoints.lean#l135-trace_maximalreal_eq_add_star)

若 $\mu$ 在 $F$ 中是平方，直接取 $M=F$，所得两平方通过常数嵌入给出所求。若 $\mu$ 不是平方，取 $M=F[J]/(J^2-\mu)$，这是数域，且 $m=J$。两种情形所得等式均是所述二次代数内的范数方程。

[Lean 源码](/?file=src%2FLib%2FAdelic%2FLandherr%2FSumOfTwoSquares.lean&view=source&end=41#L14)
