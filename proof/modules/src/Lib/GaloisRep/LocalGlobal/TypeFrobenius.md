# Parahoric 类型下的惯性与 Frobenius

### L26 galRep_of_parahoric_type

设非零 $y$ 在题设的 Hecke 等型分量与 parahoric 特征空间的交中，且分裂位点 $w$ 不在 $\ell$ 上。用标准空间的识别化到标准模型。$\ell\notin w$ 使 $\ell$ 在 $A$ 的赋值为 $1$。给定类型的向量在对角单位下有指定标量。若置换保持这些标量，特别保持题设的 $d_i$，分块假设保证它保持各块，因而其置换矩阵也属 parahoric 群并按同一类型作用。排序指数引理结合局部表示的酉性，给指数特征 $\theta$、在 $y$ 上非零的指数泛函、排序置换 $\sigma$，以及 $y$ 的循环张成中具有排序后特征的 Iwahori 特征向量。对任一局部单位 $\epsilon$，$\theta_i(\epsilon)$ 是相应对角标量，所以 $\theta_i(u)=d_i$。 [由 parahoric 类型选取排序指数](/proof/notes?file=src%2FLib%2FLocalGL%2FIwahori%2FSortedExponents.lean#l108-exists_sorted_of_type)

循环张成中的非零向量仍有原 Hecke 本征系统。用它对附随 Galois 表示应用指数特征的局部–整体相容性。若分解群元素 $g$ 的逆在剩余域作用为 $q_w^k$ 次幂，且其 Artin 类来自乘法赋值为 $\exp(-k)$ 的局部元素，该引理给排序后各 $\theta_{\sigma(i)}$ 在此局部元素上的值在 $\iota_\ell$ 下的像作为消去多项式的根。特别地，$k=0$ 且 $g$ 属惯性群时，由惯性像有限，任一在这些根上消失的多项式都消去 $g$ 的矩阵。取 $g=\tau$ 得关于 $T$ 的断言。交换子 $s\tau s^{-1}\tau^{-1}$ 属惯性群，其 Artin 类来自 $1$。用同一结论和 $X-1$ 得其矩阵为单位，故 $F$ 与 $T$ 交换。 [指数特征的局部–整体相容性](/proof/notes?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FEigencharCompatibility.lean#l37-attachedlocal_global_of_eigencharacter) · [有限惯性像上的根判据](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FGoodCriterion.lean#l40-isfinitetypeataeval_eq_zero_of_roots)

最后 $s\tau^b$ 的逆仍给同一剩余域 Frobenius，因为 $\tau$ 在惯性群。其 Artin 类由 $\varpi u^b$ 给出，乘法赋值仍为 $\exp(-1)$。应用上述 $k=1$ 的多项式等式，由 $\theta_i$ 乘法性及 $\theta_i(u)=d_i$ 得根 $\iota_\ell(\theta_i(\varpi)d_i^b)$。用置换重排消去 $\sigma$，得到所需乘积。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FTypeFrobenius.lean&view=source&end=45#L26)

### L50 hecke_eq_frob_on_parahoricEigenspace

写 $T_0=x.\mathrm{galRep}(\tau)$ 的矩阵、$T=T_0-1$。$U$ 保持等型分量 $x$ 及给定的 parahoric 特征空间，分别由局部群代数作用及 Hecke 算子保特征空间得到。对 $G$ 作 Horner 归纳，零和加常数由线性性。乘 $X$ 时先用归纳假设到 $Uy$，再对 $y$ 用一次式。一次式中的辅助矩阵可任取。将已求值的低次多项式乘在它的右侧，利用迹的循环性及多项式与 $F$ 交换，得到所需的迹。 [Hecke 算子保 parahoric 特征空间](/proof/notes?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeOnLineStabiliser.lean#l31-heckecoset_mem_parahoriceigenspace)

若一次式不成立，两向量之差 $z\ne0$ 仍在两个空间的交中。单位矩阵的作用给 $\chi(1)=1$。因 $\chi(u)^{(\#n)!}\ne1$，有 $\chi(u)\ne1$；并由假设知它非零。对角标量为第 $0$ 项 $\chi(u)$，其余为 $1$，符合上述分块条件。取所得指数 $\theta$ 与指数泛函 $l$，有 $l(z)\ne0$。令 $\zeta=\iota_\ell(\chi(u))$，$\alpha_i=\iota_\ell(\theta_i(\varpi))$，$q(X)=\prod_{i\ne0}(X-\alpha_i)$。惯性消去式对 $(X-1)(X-\zeta)$ 给 $TT_0=\zeta T$，且 $F$ 与 $T$ 交换。故将 $FT_0^b$ 的消去式右乘 $T$，可用 $\zeta^b F$ 替换作用在 $T$ 上的 $FT_0^b$。第 $0$ 因子成为 $\zeta^b(F-\alpha_0 I)$，其余给 $q(\zeta^b F)$。因 $\zeta\ne0$，消去这个共同标量并展开，得到 [parahoric 类型给出的惯性及 Frobenius 等式](/proof/notes?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FTypeFrobenius.lean#l26-galrep_of_parahoric_type)
$$
\sum_{i<\#n}(\zeta^b)^i q_i F^i(F-\alpha_0 I)T=0 .
$$
对 $0\le b<\#n$，$\zeta^b$ 两两不同。否则某个正差小于 $\#n$ 且整除 $(\#n)!$，迫使 $\zeta^{(\#n)!}=1$。逐矩阵元用 Vandermonde 引理 `eq_zero_of_forall_index_sum_pow_mul_eq_zero`，第 $0$ 系数为零。$q_0$ 是非零特征值的带符号积，故 $FT=\alpha_0 T$。

另一方面，Hecke 陪集公式将 $Uy$ 写成对角作用后取紧平均并乘 $q_w^{\#n-1}$。应用指数泛函，用 $l$ 的平均公式以及 $y$ 的固定性去掉平均。指数式中的模因子按 $\varpi$ 的范数与这个幂抵消，得 $l(Uy)=\theta_0(\varpi)l(y)$。代入两边的迹，并用 $FT=\alpha_0T$，经 $\iota_\ell^{-1}$ 后两个标量一致，故 $l(z)=0$，矛盾。一次式成立，完成归纳。 [分解首对角坐标的 Hecke 陪集](/proof/notes?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean#l64-heckecoset_mulsingle_zero_eq) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FTypeFrobenius.lean&view=source&end=82#L50)
