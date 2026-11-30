# Parahoric 类型下的惯性与 Frobenius

### L26 galRep_of_parahoric_type

先用标准空间的识别化到标准模型。$\ell\notin w$ 使 $\ell$ 在 $A$ 的赋值为 $1$。给定类型的向量在对角单位下有指定标量。如果置换保持这些对角标量，特别保持题设的 $d_i$，假设保证它保持每个块。其置换矩阵因而在 Parahoric 群内，并按同一类型作用。对这些性质和局部表示的酉性用 `exists_sorted_of_type`，得到指数特征 $\theta$、在 $y$ 非零的指数泛函，以及排序置换 $\sigma$ 和 $y$ 的循环跨度内具有排序后特征的 Iwahori 特征向量。对于所有局部单位 $\epsilon$，$\theta_i(\epsilon)$ 是相应对角标量，所以 $\theta_i(u)=d_i$。

循环跨度中的该非零向量仍有原来的 Hecke 本征系统。以它对附带伽罗瓦表示应用 `local_global_of_eigencharacter`。若分解群元素 $g$ 的逆在剩余域作用为 $q_w^k$ 次幂，且其 Artin 类由乘法赋值为 $\exp(-k)$ 的局部元素给出，该引理给排序后的各 $\theta_{\sigma(i)}$ 在该局部量上的值作为消去多项式的根。尤其 $k=0$、$g$ 属惯性群时，由有限惯性像及 `aeval_eq_zero_of_roots`，任何在这些根上消失的多项式都消去 $g$ 的矩阵。取 $g=\tau$ 即得关于 $T$ 的断言。交换子 $s\tau s^{-1}\tau^{-1}$ 属惯性群，其阿贝尔化的 Artin 类来自 $1$，所以用同一结论和 $X-1$ 得其矩阵为单位。故 $F$ 与 $T$ 交换。

最后 $s\tau^b$ 的逆仍给同一剩余域 Frobenius，因为 $\tau$ 在惯性群。其 Artin 类由 $\varpi u^b$ 给出，乘法赋值仍为 $\exp(-1)$。应用上述 $k=1$ 的多项式等式，由 $\theta_i$ 乘法性及 $\theta_i(u)=d_i$ 得根 $\iota_\ell(\theta_i(\varpi)d_i^b)$。用置换重排消去 $\sigma$，得到所需乘积。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FTypeFrobenius.lean&view=source&end=45#L26)

### L50 hecke_eq_frob_on_parahoricEigenspace

写 $T_0=x.\mathrm{galRep}(\tau)$ 的矩阵、$T=T_0-1$。$U$ 保持 $x$ 及给定的 Parahoric 特征空间，分别用局部群代数作用及 `heckeCoset_mem_parahoricEigenspace`。对 $G$ 作 Horner 归纳，零多项式和加常数的步骤由线性性。乘 $X$ 的步骤归约到一次式的迹等式，允许右侧迹中再乘一个系数矩阵，来自已求值的较低次多项式。

若该一次式不成立，两个向量的差 $z\ne0$ 仍在上述两个空间的交。对 $z$ 的单位矩阵作用给 $\chi(1)=1$。因 $\chi(u)^{(\#n)!}\ne1$，$\chi(u)\ne1$。对角标量因而是第 $0$ 项 $\chi(u)$、其他项 $1$，满足 L26 的分块条件。取 L26 给的 $\theta$ 与指数泛函 $l$，其 $l(z)\ne0$。令 $\zeta=\iota_\ell(\chi(u))$，$\alpha_i=\iota_\ell(\theta_i(\varpi))$，$q(X)=\prod_{i\ne0}(X-\alpha_i)$。将 L26 的惯性消去性质用到 $(X-1)(X-\zeta)$，得 $TT_0=\zeta T$，且 $F$ 与 $T$ 交换。故对 $FT_0^b$ 的多项式等式右乘 $T$，可用 `aeval_semiconj` 以 $\zeta^b F$ 替换作用在 $T$ 上的 $FT_0^b$。第 $0$ 因子成为 $\zeta^b(F-\alpha_0 I)$，其余因子为 $q(\zeta^b F)$。因 $\zeta\ne0$，消去该标量后按系数展开，得到
$$
\sum_{i<\#n}(\zeta^b)^i q_i F^i(F-\alpha_0 I)T=0 .
$$
对 $0\le b<\#n$，$\zeta^b$ 两两不同。否则某个正差小于 $\#n$ 且整除 $(\#n)!$，迫使 $\zeta^{(\#n)!}=1$。逐矩阵元用 Vandermonde 引理 `eq_zero_of_forall_index_sum_pow_mul_eq_zero`，第 $0$ 系数为零。$q_0$ 是非零特征值的带符号积，故 $FT=\alpha_0 T$。

另一方面 `heckeCoset_mulSingle_zero_eq` 把 $Uy$ 写成对角作用后取紧平均并乘 $q_w^{\#n-1}$。应用指数泛函，平均由 $l$ 的平均不变性消去，且 $y$ 是原固定向量。指数式中的模因子按 $\varpi$ 的范数与这个幂抵消，得到 $l(Uy)=\theta_0(\varpi)l(y)$。代入两边迹和 $FT=\alpha_0T$，经 $\iota_\ell^{-1}$ 后两个标量相同，所以 $l(z)=0$，矛盾。一次式成立，归纳完成。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FTypeFrobenius.lean&view=source&end=82#L50)
