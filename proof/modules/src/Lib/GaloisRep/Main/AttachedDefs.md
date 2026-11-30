# 附着表示与球形局部相容性

### L16 Attached

给 $\rho:H\to\operatorname{GL}_n(\overline{\mathbb Q}_\ell)$、$j:H\to\operatorname{Gal}(\Omega/E)$ 和局部多项式族 $P_w$，要求 $\rho$ 连续、满足 `IsTraceNondeg`，并且 $j$ 是开映射。最后，对每个 $\eta>0$，沿 `mostFrobenii E` 滤子最终有如下条件。若 $y$ 对应位 $w$，$x$ 满足 $j(x)=y.\mathrm{frob}$，则 $\rho(x)$ 的特征多项式与将 $P_w$ 经 $\iota_\ell$ 传送所得的多项式，对每个系数位置的差的范数都至多 $\eta$。未指定 $j$ 时，默认使用恒等映射。 [迹配对非退化的定义](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean#l62-istracenondeg) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FAttachedDefs.lean&view=source&end=18#L16)

### L25 SphericalCompat

固定秩参数 $N$ 和位 $w$。对标准空间中每个权重 $\kappa$ 的特征形式 $f$ 及其特征多项式族 $P$，要求存在满足 `Attached P` 的表示。其次，对任一这样的表示 $r$，若 $f$ 被 $w$ 处的标准极大紧子群固定，则对每个高于 $w$ 的位 $A$，要求 $r$ 满足 `IsGoodAt`。即在 $\ell$ 于 $A$ 为单位时惯性作用平凡，并且沿每个诱导 $A$ 的 $\ell$ 进嵌入所得局部表示为晶体。其跳跃须由 `HasJumpsAt` 与 $\operatorname{jumps}(\kappa,N)$ 匹配。若在 $w$ 有球形 Hecke 多项式 $Q$，则对于其逆为算术 Frobenius 的 $s$，传送到 $\overline{\mathbb Q}_\ell$ 的 $Q$ 须满足 `PolyKillsAt r A s`，即相应的局部多项式消去条件。 [非分歧与晶体条件](/proof/notes?file=src%2FLib%2FGaloisRep%2FMain%2FLocalEmbedding.lean#l30-isgoodat) · [指定 Hodge–Tate 跳跃](/proof/notes?file=src%2FLib%2FGaloisRep%2FMain%2FLocalEmbedding.lean#l52-hasjumpsat) · [局部多项式消去条件](/proof/notes?file=src%2FLib%2FGaloisRep%2FMain%2FLocalEmbedding.lean#l40-polykillsat) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FAttachedDefs.lean&view=source&end=29#L25)

### L31 isRoot_of_isRoot_charpoly

由 `charpoly_dvd_charpoly_aeval_comp`，$\chi_M$ 整除 $\chi_{P(M)}\circ P$。假设 $P(M)=0$，右边就是 $P^n$，其中 $n$ 表示矩阵维数。若 $\chi_M(x)=0$，则 $P(x)^n=0$，且由指数为零时右边为 $1$ 可知在这个根的情形指数必为正。域中无非零幂零元，故 $P(x)=0$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FAttachedDefs.lean&view=source&end=32#L31)
