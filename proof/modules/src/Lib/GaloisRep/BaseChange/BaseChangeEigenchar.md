# 扭曲迹、有限位置匹配与弱基变换

### L33 twisted_trace_identity

由 exists_twisted_weightRep_trace 取有理酉群的基变换、权重交织算子及扭曲迹公式。有限阿代尔与有理矩阵两处的 Galois 下降分别说明，固定点来自下方的有限阿代尔群与有理酉群。将群作用同态、扭曲范数和权重交织代入两侧的 isSampleTotal_twisted_trace，得两个非零归一化常数和扭曲侧交织算子；后者保持所给开级的空间。

下面比较两组有限迹和的项。对有非零贡献的特征多项式，IsMatchingPair 给范数根多项式。由 exists_global_root，用其有理与阿代尔因子构造在所需矩阵上可逆的多项式值。existsUnique_isRootQuotient 给这些值对应的两个矩阵商 $A,B$；它们与共轭相容，并将扭曲范数恒等式化为关于 $A$ 的等式。用 $B$ 和 $A$ 变换下方的点对，在匹配函数的取值等式、扭曲 $K$ 不变性和权重迹恒等式下，所得项与原项同权。反过来，给定有贡献的扭曲点对，先取扭曲范数 $\nu$。它与扭曲作用半共轭，故其特征多项式固定，适用同一根构造。匹配条件使经 $A$ 校正的范数一余循环落在 $K$；题设给 $K$ 内的解。再用 hasse_principle_coboundary 解有理余循环，两个固定点下降分别恢复下方的两分量。恢复的陪集条件及唯一性由矩阵商对共轭的相容性和两个下降映射的单射性得到。因此 mul_eq_of_double_count 可用于两组迹和。将两个非零常数相除，得到所需迹比例。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeEigenchar.lean&view=source&end=116#L33)

### L120 IsWeakBaseChange

要求例外集 $Z$ 有限。在 $Z$ 及其共轭之外，对每个 $u\mid w$ 分别要求两条传递：满足 IsStepUnramifiedAt 时，下方球形性传到上方；满足 IsMatched 时，下方的任一 Hecke 多项式也是上方的 Hecke 多项式。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeEigenchar.lean&view=source&end=123#L120)

### L128 IsLocalMatching

选非恒等 Galois 元、上下方有限阿代尔群到局部群的收缩。要求函数在相应级双不变，收缩支撑于 $Z$ 及其上方，且上方级受 Galois 稳定、拉回等于下方级。另要求上方拉回级开，并包含于局部级内一个可解扭曲余循环的群 $K$；所有指标 $j\in P$ 的函数经两收缩成为 $K$ 上的匹配对。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeEigenchar.lean&view=source&end=133#L128)

### L139 isLocalMatching_empty

在素次数扩张取非恒等 Galois 元，两个收缩取到平凡群的唯一映射。空位置集的局部级及支撑条件使余循环可用单位元解。对常数 $1$ 的匹配取单位根多项式，扭曲不变、范数及取值条件都归为单位元等式。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeEigenchar.lean&view=source&end=143#L139)

### L151 exists_isWeakBaseChange_of_matching

从局部匹配取 $K$、局部收缩及非恒等 $\sigma$。用 exists_baseChange_level 选上方各位置的外部级，兼顾原形式的固定性及无分歧位置的极大紧级。将它与给定上方局部级相交，得稳定开级 $\mathcal L$。下方取其基变换逆像；两侧的级空间都有限维。保留例外集外、在上方为极大紧且满足 IsMatched 的位置，使用 exists_remaining_places 选剩余的辅助位置。exists_commuting_hecke_family 将局部算子和这些位置的球 Hecke 算子同时限制到两侧有限级，保留题设的交换式。

分开 $Z$ 上方及其补集求范数一余循环的原像：前者用 hM，后者用外部级的基变换性质；两段按阿代尔分量相乘，满足 L33 的假设。用 exists_hecke_stable_matching 取得受所需球 Hecke 乘积保持的匹配对族。该族和 $P$ 中局部的匹配对相乘，并用 L33 给迹比例。以 $j_0$ 的非零迹条件、$P$ 对乘算子的稳定性，以及原向量的各球形广义特征空间，应用 exists_eigenvector_of_trace_identity。得到上方非零向量 $f'$，在 $A'_{j_0}$ 的像中，且在要求的局部算子上取特征值 $\theta$。它在相应上方球 Hecke 算子上也是特征向量；这些位置由开级条件覆盖所需的几乎所有位置，故可选 Hecke 多项式族使它成为特征形式。

最后核对弱基变换的两个条件。对例外集外满足 IsStepUnramifiedAt 且下方球形的地方，外部级构造包含上方极大紧，故 $f'$ 球形。若下方位满足 IsMatched 且给出 Hecke 多项式，上方选定素位的 Hecke 特征值由匹配的算子族等同于给定值。L33 的交织算子把一个上方素位的算子搬到其 $\sigma$ 共轭，迹取向量引理中的相容等式使特征值一起传递。$\sigma$ 生成素次数扩张的 Galois 群，故所有上方素位的特征值一致，且由局部剩余域阶相同，给同一个 Hecke 多项式。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeEigenchar.lean&view=source&end=239#L151)

### L246 isLocalMatching_proIwahori

以唯一上方位置 $u$ 及其下方位的取分量映射作局部收缩，并把指标按 Fin 重排。唯一性使 $\sigma$ 固定 $u$，局部作用保持赋值；由整数阿代尔的 tame 条件取得局部迹一元和主单位的范数原像。于是上下方的 pro-Iwahori 级在基变换下相容且开，双陪集示性函数双不变。对范数一的级元素，在 $u$ 分量用 exists_coboundary_proIwahori，再用 embedAtSplit 放回全局，满足 CocyclesSplit 的支撑要求。

对严格支配的对角元，用 proIwahori_doubleCoset_match。它需要的固定元下降由阿代尔 Galois 下降给出，需要的主单位范数原像由单位置阿代尔嵌入后应用 tame 范数结论再在 $u$ 取值。由此得到局部多项式根及双陪集示性函数的匹配。令根在 $u$ 外为单位；$\mu$ 在下方局部平凡，故 isNormRoot_of_one_side 将此根提升为符合全局行列式条件的 NormRoot。逐分量求阿代尔范数，在 $u$ 处是对 $\sigma$ 的各次幂求积，即 localNorm。由此识别下方双陪集，得到所需 IsLocalMatching。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeEigenchar.lean&view=source&end=295#L246)

### L305 exists_baseChange_isIwahoriEigen

localNorm 保持并反映支配赋值次序。将 pro-Iwahori 双陪集算子写成平均算子乘 iwahoriDegree；由 iwahori_operator_mul，支配对角元的算子交换，相乘对应对角元相乘。严格支配在再乘支配元时保持，故 L151 的稳定指标条件成立。取 exists_iwahoriHeckeHom_injective 给的严格支配元作 $j_0$。给定的 Iwahori 特征向量非零，且处在要求的级及广义特征空间中；在这些空间上 $j_0$ 的特征值是非零的次数乘特征标值，所以其有限维迹非零。以 L246 的配对和这组特征值应用 L151，得非零上方特征形式以及弱基变换。最后除去双陪集的次数因子，并用局部范数与归一绝对值相容，将所得支配算子特征值写为各 $\theta_i\circ\operatorname{Nm}$ 组成的 torusChar。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeEigenchar.lean&view=source&end=325#L305)
