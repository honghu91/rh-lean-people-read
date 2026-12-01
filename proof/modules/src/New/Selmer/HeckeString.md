# 归一化 Hecke 多项式中的 Tate 根串

### L15 exists_integral_multiple_eval_one

设 $B$ 首一，$C$ 的系数都在赋值环内，且 $AB$ 和 $A'B$ 的系数都模极大理想同余于 $C$。记多项式的系数范数为 $\|F\|_{\rm coeff}=\max_i|[X^i]F|_\ell$。非阿基米德三角不等式给

$$
\|(A-A')B\|_{\rm coeff}<1,\qquad \|AB\|_{\rm coeff}\le1.
$$

首一除法的系数界 $\|F\|_{\rm coeff}\le\|FB\|_{\rm coeff}$ 给 $\|A-A'\|_{\rm coeff}<1$ 及 $\|A\|_{\rm coeff}\le1$。在 $X=1$ 处求值后，$|A(1)-A'(1)|_\ell<1$，而假设 $|A'(1)|_\ell\ge1$，所以 $|A(1)|_\ell=1$。取 $e=A/A(1)$ 即得整多项式，满足 $A\mid e$ 和 $e(1)=1$。 [首一除法的系数界](/proof/notes?file=src%2FLib%2FGaloisRep%2FWeightCongruence%2FWeightCongruence.lean#l168-norm_coeff_le_of_mul_monic "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 构造 $e$](/?file=src%2FNew%2FSelmer%2FHeckeString.lean&view=source&end=26#L13)

### L30 exists_eventually_no_eigenvalue_one

设 $T$ 连续，$T(\delta_i)=y^i A$，且 $1\le j\le4n+2$ 时 $|y^j-1|_\ell=1$，其中 $n$ 是矩阵的阶。若在每个 $\delta_i$ 的邻域内都无法保证 $|\det(1-T)|_\ell\ge1$，则每个 $\delta_i$ 本身都满足 $|\det(1-T(\delta_i))|_\ell<1$。因为行列式连续，且在非阿基米德域内 $\{x:|x|_\ell<1\}$ 是闭集。 [Lean 源码 · 把邻域条件化为逐点条件](/?file=src%2FNew%2FSelmer%2FHeckeString.lean&view=source&end=37#L28)

取 $i=0,\ldots,n$。把 $\det(1-y^i A)$ 写成各特征根的因子之积，知每个 $i$ 有一个 $A$ 的特征根 $\lambda_i$ 满足 $|1-y^i\lambda_i|_\ell<1$。若 $i<j$ 且 $\lambda_i=\lambda_j$，两个近 $1$ 的量之差范数小于 $1$，但

$$
|y^j\lambda_i-y^i\lambda_i|_\ell
=|y^i\lambda_i|_\ell\,|y^{j-i}-1|_\ell=1.
$$

于是 $\lambda_0,\ldots,\lambda_n$ 互异，与特征多项式次数为 $n$ 矛盾，所求邻域因此存在。 [Lean 源码 · 用根数得到矛盾](/?file=src%2FNew%2FSelmer%2FHeckeString.lean&view=source&end=42#L35)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FHeckeString.lean&view=source&end=42#L30)

### L52 isRoot_hecke_string

设本征形式的归一化表示 $N(g)=\chi(g)R(g)$ 对每个 $g$ 都有特征值 $1$。在分裂且不在 $\ell$ 上方的位点 $w$，记位点范数为 $q$，几何 Frobenius 为 $\phi$。球形局部整体相容给出 $\iota_\ell(S)(R(\phi))=0$。归一化字符满足 $\chi(\phi)=\iota_\ell(\nu)^{-1}$，其中 $\nu$ 为该处的自守 Frobenius 标量。因此 $N(\phi)$ 的特征值 $1$ 对应于 $R(\phi)$ 的特征值 $\iota_\ell(\nu)$，得到 $S(\nu)=0$。 [球形局部整体相容性](/proof/notes?file=src%2FLib%2FGaloisRep%2FMain%2FSphericalAllRanks.lean#l16-sphericalcompat_std) · [Lean 源码 · 把特征根 $1$ 送到 Hecke 多项式](/?file=src%2FNew%2FSelmer%2FHeckeString.lean&view=source&end=62#L49) · [归一化字符的 Frobenius 值](/proof/notes?file=src%2FNew%2FSelmer%2FAptTupleDefs.lean#l73-chioneinv_spec)

局部表示的酉性和非零球形本征向量允许应用根串引理。写 $t=\#n-\#r$，自守标量的定义给 $|\nu|^2 q^t=q^{\#n}$，这里用复绝对值。根串引理于是推出 $\nu,\nu q,\ldots,\nu q^{t-1}$ 都是 $S$ 的根。 [酉球形表示的根串引理](/proof/notes?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean#l166-isroot_string_of_norm)

### L68 eventually_heckePoly_eq_string_mul

在 Frobenius 滤子中取同时满足局部整体相容的系数估计和分裂、非 $\ell$ 条件的位点。记其几何 Frobenius 为 $\phi$，取 $d=\iota_\ell^{-1}(\chi(\phi))^{-1}$。根串引理给出 $H(dX)$ 的根 $q^i$，$0\le i<t$。由于 $q>1$，这些线性因子两两互素，得到

$$
H(dX)=\left(\prod_{0\le i<t}(X-q^i)\right)T(X).
$$

转到 $\ell$ 进域后记 $B=\prod_{0\le i<t}(X-\operatorname{cyc}(\phi)^{-i})$，$A=\chi(\phi)^{\#n}\iota_\ell(T)$，$C=\operatorname{charpoly}N(\phi)$。局部整体相容给 Hecke 与 Galois 特征多项式的系数差范数至多 $1/2$。变量缩放将前者变成 $AB$，因 $\chi(\phi)$ 是单位，系数差仍小于 $1$。由假设，$C$ 整，且 $A'B$ 也逐系数模极大理想同余于 $C$，其中 $|A'(1)|_\ell\ge1$。对这四个多项式应用首一除法的结论，得整 $e$ 使 $A\mid e$ 且 $e(1)=1$。标量 $\chi(\phi)^{\#n}$ 可逆，因而 $\iota_\ell(T)\mid e$。 [Lean 源码 · 分出根串](/?file=src%2FNew%2FSelmer%2FHeckeString.lean&view=source&end=81#L64) · [Lean 源码 · 缩放后核对同余](/?file=src%2FNew%2FSelmer%2FHeckeString.lean&view=source&end=87#L82) · [构造整多项式 $e$](#l15-exists_integral_multiple_eval_one)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FHeckeString.lean&view=source&end=87#L68)
