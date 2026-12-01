# 扭曲迹、有限位置匹配与弱基变换

### L33 twisted_trace_identity

设 $E'/E$ 为扩张步，$\sigma\ne1$，$L\le K\le K_f(E')$，其中 $L$ 开且 $\sigma$ 稳定。假设了 $K$ 中的范数一余循环可在 $K$ 内分解。记 $i,j$ 分别为有限阿代尔酉群和有理酉群的基变换嵌入，$e_0,e$ 为两边从有理到有限阿代尔的嵌入，$\omega$ 为 $\sigma$ 在上方有理点上的作用。二者分别按环元素下降，故上方阿代尔固定点来自 $i$，上方有理固定点来自 $j$。取基变换权的交织算子 $s$，使 $s\rho(\delta)=\rho(\omega\delta)s$，且当 $N_\omega(\delta)=j(\gamma)$ 时，$\operatorname{tr}(\rho(\delta)s)=\operatorname{tr}\rho_0(\gamma)$。这里 $N_\omega,N_\sigma$ 均取扩张次数那么多的因子。置 $t(\psi)=s\circ\psi\circ\sigma^{-1}$，它把右平移按 $\sigma$ 交织，并保持 $L$ 不动空间。对下方用恒等扭转，对上方用 $t$，应用带权迹公式。两个非零归一化常数分别记 $c,d$，相应样本的被积函数为

$$
F(x,\gamma)=f(x^{-1}e_0(\gamma)x)\operatorname{tr}\rho_0(\gamma),\qquad
F'(y,\delta)=\varphi(y^{-1}e(\delta)\sigma(y))\operatorname{tr}(\rho(\delta)s).
$$

各侧的传送条件同时要求阿代尔分量落在 $K_0=i^{-1}(K)$ 或 $K$，并要求有理分量满足相应的共轭或扭共轭等式。 [Galois 固定阿代尔的下降](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean#l88-adelemap_galois_descent) · [素数次扩张的不动域](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean#l83-galois_descent_prime) · [基变换权的扭曲迹](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeWeight.lean#l129-exists_twisted_weightrep_trace) · [带权扭曲迹公式](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FTwistedTraceSum.lean#l85-spaceissampletotal_twisted_trace)

令 $\nu$ 为上方有理酉矩阵，只考虑其特征多项式 $P$ 被 $\sigma$ 固定且出现在某个匹配函数的支撑像中。用匹配条件取范数根 $z$，再用全局根引理取有理多项式 $w$ 和阿代尔多项式 $b$，使 $X=w z\sigma(b)$ 在 $e(\nu)$ 的值可逆，且 $X$ 的根商也是 $b$ 的根商。这里正常矩阵的特征多项式根基消去 $\nu$；$w(\nu)$ 的可逆性由 $X$ 的可逆性逐项给出，因为三个因子的行列式之积为单位。令 $A_\nu,B_\nu$ 分别为 $w(\nu), X(e(\nu))$ 的根商。它们随 $\nu$ 的共轭而共轭，并分别与 $\nu,e(\nu)$ 交换。

若 $\delta\omega(\nu)=\nu\delta$，就将 $B_\nu$ 的根商关系先映过 $\sigma$，再经 $e(\delta)$ 共轭，得到 $\sigma(b)$ 在 $e(\nu)$ 的根商。用根商乘法以及 $X$ 的根商唯一性，解出 $z$ 在 $e(\nu)$ 的根商

$$
R=e(\delta)\sigma(B_\nu)^{-1}e(\delta)^{-1}e(A_\nu)^{-1}B_\nu,
\qquad R^{-1}e(\delta)=B_\nu^{-1}e(A_\nu\delta)\sigma(B_\nu).
$$

扭曲范数的根商公式给出 $N_\sigma(e(\delta))=e(\nu)N_\sigma(R^{-1}e(\delta))$。后一范数按上式是 $B_\nu^{-1}e(N_\omega(A_\nu\delta))B_\nu$。当 $\nu=j(\gamma)$ 时取 $\delta=A_\nu^{-1}$，于是 $N_\omega(A_\nu^{-1})=j(\gamma)$。当 $\nu=N_\omega(\delta)$ 时，消去 $e(\nu)$ 可得 $N_\omega(A_\nu\delta)=1$。

对下方样本 $(x,\gamma)$，若 $F(x,\gamma)\ne0$，则 $\nu=j(\gamma)$ 的特征多项式满足取根条件。对应的上方样本取 $m(x,\gamma)=(B_\nu^{-1}i(x),A_\nu^{-1})$。其局部扭共轭项是 $R$ 经 $B_\nu^{-1}i(x)$ 搬移后的根商，其范数等于 $i(x^{-1}e_0(\gamma)x)$，因为 $N_\omega(A_\nu^{-1})=j(\gamma)$ 且 $B_\nu$ 与 $e(\nu)$ 交换。故匹配条件给出函数值相同，交织权的迹公式给出迹因子相同。对于任何有传送元到达此样本的上方点，局部项仅改变一个 $K$ 中的扭共轭，迹因子由 $s$ 的交织关系和迹的循环性保持，故被积函数值仍相同。这也适用于取根条件成立而 $F(x,\gamma)=0$ 的下方点。

反过来，给定 $F'(y,\delta)\ne0$，令 $\nu=N_\omega(\delta)$。由 $\delta\omega(\nu)=\nu\delta$，该特征多项式固定，且局部项的非零性使它满足取根条件。令 $a=y^{-1}R y$，则它是局部范数 $y^{-1}e(\nu)y$ 的根商。匹配给出校正后的余循环 $a^{-1}y^{-1}e(\delta)\sigma(y)\in K$。它是 $e(A_\nu\delta)$ 经 $B_\nu y$ 扭共轭的结果，范数为一。取 $k\in K$ 分解这个余循环，得到 $e(A_\nu\delta)\sigma(B_\nu y k)=B_\nu y k$。酉群的 Hasse 原理于是给出有理点 $g$，满足 $A_\nu\delta\,\omega(g)=g$。以下两式右侧分别被阿代尔和有理 Galois 作用固定，由固定点下降确定 $x_0,\gamma_0$：

$$
i(x_0)=e(g)^{-1}B_\nu y k,\qquad j(\gamma_0)=g^{-1}\nu g.
$$

对从 $(x,\gamma)$ 到 $(x_0,\gamma_0)$ 的下方传送元 $h$，取其对应上方传送元 $(g j(h))^{-1}$，记 $C=g j(h)$。下方有理条件给 $j(\gamma)=C^{-1}\nu C$，故根商按 $C$ 共轭。有理上方传送条件化为 $A_\nu^{-1} C\omega(C)^{-1}=\delta$，这由 $g$ 的余循环等式成立。阿代尔传送条件化为 $i(x^{-1}e_0(h)^{-1}x_0)k^{-1}\in K$，由下方阿代尔条件成立。反向取任一这样的上方传送元 $C^{-1}$。对其有理条件取范数，得 $j(\gamma)=C^{-1}\nu C$。根商共轭相容性再给出 $C\omega(C)^{-1}=A_\nu\delta=g\omega(g)^{-1}$，故 $g^{-1}C$ 被 $\omega$ 固定，有唯一的下方原像 $h$。上述阿代尔条件随之恢复，证明两传送集合双射。

因此带权双计数给 $c\operatorname{tr}(T't)=d\operatorname{tr}(T)$。除以 $c$ 就是所需迹比例。 [匹配对的定义](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FOrbitClassSum.lean#l39-ismatchingpair) · [正规矩阵由特征多项式根基消去](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean#l70-aeval_radical_charpoly) · [全局范数根的构造](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FWeilDataExtension.lean#l21-exists_global_root) · [根商的存在唯一性](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean#l136-uexistsunique_isrootquotient) · [根商的扭曲范数公式](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean#l155-isrootquotienttwistednorm_eq_mul) · [酉余循环的 Hasse 原理](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean#l96-uhasse_principle_coboundary) · [样本总量的带权双计数](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSmoothMatrices.lean#l74-issampletotalmul_eq_of_double_count) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeEigenchar.lean&view=source&end=116#L33)

### L120 IsWeakBaseChange

要求例外集 $Z$ 有限。在 $Z$ 及其共轭之外，对每个 $u\mid w$ 分别要求两条传递。若 $w$ 满足 IsStepUnramifiedAt 且下方形式在 $w$ 球面不变，则上方形式在 $u$ 球面不变。若 $w$ 满足 IsMatched，且下方形式在分裂位 $w$ 具有给定 Hecke 多项式，则上方形式在 $u$ 具有同一 Hecke 多项式。 [扩张步的不分歧条件](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeLevel.lean#l20-isstepunramifiedat) · [匹配位条件](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean#l79-ismatched) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeEigenchar.lean&view=source&end=123#L120)

### L128 IsLocalMatching

要求 $Z$ 有限。选非恒等 Galois 元和上下方有限阿代尔群到局部群的收缩，由 $Z$ 及其上方的位置支撑。函数在相应局部级双不变，上方拉回级受 Galois 作用保持，沿基变换拉回后等于下方拉回级。上方拉回级须开，并包含在某个 $K$ 中，后者包含于相应最大局部级且可在指定幂等元上分解扭曲余循环。对所有 $j\in P$，要求两函数经各自收缩拉回后构成 $K$ 上的匹配对。 [局部收缩条件](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FTwistedTraceSum.lean#l18-islocalretraction) · [按幂等元分解余循环](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FOrbitClassSum.lean#l46-cocyclessplit) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeEigenchar.lean&view=source&end=133#L128)

### L139 isLocalMatching_empty

在素次数扩张取非恒等 Galois 元，两个收缩取到平凡群的唯一映射。空位置集的幂等元为 $0$，上下方拉回级都是全群。取 $K$ 为全群。余循环条件由 $t=1$ 给出，因为在幂等元 $0$ 上的等式恒成立。常数函数 $1$ 的匹配根取常数多项式 $1$。在 $0$ 上根商条件恒成立，函数值相等和陪集条件也自动满足。 [存在非恒等 Galois 元](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean#l158-isstepexists_gal_ne_one) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeEigenchar.lean&view=source&end=143#L139)

### L151 exists_isWeakBaseChange_of_matching

设 $E'/E$ 是扩张步，$E'$ 稳定不分歧，且给定局部匹配及起始指标 $j_0\in P$。假设两边的局部 Hecke 算子族在对应级的不动空间上交换。指定算子左乘保持匹配指标集 $P$，且下方含原形式的稳定空间与规定的广义特征空间相交后，只要所得空间有限维，$A_{j_0}$ 在其上的迹非零。从局部匹配中取 $K$、局部收缩及非恒等 $\sigma$。基变换层级引理选出上方的外部级，其下方拉回固定原形式，并在要求的无分歧处取最大紧级。将外部级与给定上方局部拉回级相交，得稳定开级 $\mathcal L$。下方取基变换逆像，两侧级空间有限维。保留例外集外、上方为最大紧且分裂匹配的下方位点，并将其与剩余位点分开。局部和球面 Hecke 算子可同时限制到两侧级空间，且保持交换关系。 [基变换层级的构造](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeLevel.lean#l57-exists_basechange_level) · [剩余位置的分解](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FTwistedTraceSum.lean#l71-exists_remaining_places) · [交换的 Hecke 算子族](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FTwistedTraceSum.lean#l28-exists_commuting_hecke_family)

对 $Z$ 上方用局部匹配的余循环分解，对补集用外部级的分解。两个见证分别在另一块为一，故按阿代尔分量相乘给出扭曲迹恒等式所需的全局分解。取对球面 Hecke 作用稳定的匹配函数对。由于 $Z$、所保留球面位与剩余位的指示幂等元正交，将 $P$ 中的局部配对、球面位的匹配族及剩余处的同余级指标相乘，得到可用的匹配函数对及其迹比例。固定向量所在的下方空间是相应级、稳定空间及规定广义特征空间的交，且原形式的球面本征条件使它落在这些广义特征空间中。由 $j_0$ 的非零迹和算子乘积对匹配族的封闭性，用由迹比较取特征向量的引理，得上方非零 $f'$，它在 $A'_{j_0}$ 的像内，且其指定局部算子特征值为 $\theta$。它也是相应上方球面算子的特征向量。开级条件使几乎所有上方位点都适用，故能选取 Hecke 多项式族使它成为特征形式。 [球面 Hecke 作用保持匹配](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeWeight.lean#l61-exists_hecke_stable_matching) · [匹配函数对的乘积](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean#l144-ismatchingpairmul) · [扭曲迹恒等式](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeEigenchar.lean#l33-twisted_trace_identity) · [由迹比较取得共用特征向量](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSmoothMatrices.lean#l24-exists_eigenvector_of_trace_identity)

对例外集外满足 IsStepUnramifiedAt 且下方球面的位点，外部级构造包含上方最大紧，故 $f'$ 球面。若下方分裂位满足 IsMatched 且给出 Hecke 多项式，非恒等元移动各上方位点，故不在惯性群内，又因 $\mu$ 局部平凡而满足不分歧条件。上方位点因此在所保留的球面范围内。在选定的上方位点，匹配算子族给出与下方相同的 Hecke 特征值。扭曲迹恒等式的交织算子将上方位点的算子搬到其 $\sigma$ 共轭；取特征向量引理中的相容关系使特征值随之传递。$\sigma$ 生成 Galois 群，而它在同一纤维上传递，故所有上方位点的特征值一致。剩余域基数等于下方的基数，故归一化的 Hecke 多项式也一致。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeEigenchar.lean&view=source&end=239#L151)

### L246 isLocalMatching_proIwahori

设分裂位 $u$ 是下方分裂位唯一的上方位，且 $\mu$ 在下方局部群平凡。上下方取对应的分量映射和分裂嵌入作为局部收缩，并按 Fin 重排列指标。唯一性使 $\sigma$ 固定 $u$，且诱导的局部自同构保赋值。整数阿代尔在零水平的温和性给迹一元，取 $u$ 分量得到局部迹一元。上下方的 pro-Iwahori 级在基变换下相容，且拉回级开，各双陪集示性函数双不变。若上方范数一元素落在该级，用 pro-Iwahori Hilbert 90 分解其 $u$ 分量，再用分裂嵌入放回全局。所得见证在 $u$ 及其共轭外为一，且扭曲变换在这两处为一，满足 CocyclesSplit。 [分裂位的局部收缩](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FTwistedTraceSum.lean#l62-islocalretraction_atsplit) · [整数阿代尔上的温和性](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeLevel.lean#l37-exists_istameatlevel_intadelemap) · [pro-Iwahori 子群的 Hilbert 90](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FParahoricColumns.lean#l35-exists_coboundary_proiwahori)

对严格支配的对角元用 pro-Iwahori 双陪集匹配。为得到所需的局部固定元下降，将固定元素在 $u$ 处嵌入、其余分量置零，应用阿代尔 Galois 下降并在 $u$ 取值。对下方主单位 $x$，将局部的 $x-1$ 映到 $u$ 处分量，其余置零，得到 Galois 固定的整数阿代尔，且各处约化为零。按这一级的温和性取单位范数原像，使它在该层同余于一。取 $u$ 分量得到主单位范数原像。因此局部匹配引理给多项式根及两个双陪集示性函数的匹配。将根扩展为在 $u$ 外取常数多项式一。由下方 $\mu$ 局部平凡，单侧范数根引理验证全局行列式条件，并识别根商在 $u$ 的分量。逐项取阿代尔范数在 $u$ 得 $\sigma$ 各幂的乘积，恰为 localNorm，故下方双陪集确为定义所需的双陪集。 [pro-Iwahori 双陪集匹配](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FParahoricColumns.lean#l47-proiwahori_doublecoset_match) · [Galois 固定阿代尔的下降](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FUnitaryRoots.lean#l88-adelemap_galois_descent) · [单侧范数根的全局条件](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeWeight.lean#l23-isstepisnormroot_of_one_side) · [局部范数的定义](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean#l142-localnorm) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeEigenchar.lean&view=source&end=295#L246)

### L305 exists_baseChange_isIwahoriEigen

假设上方域稳定不分歧，且原形式在该唯一上方位的下方分裂位具有指定的 pro-Iwahori 特征标。localNorm 保持并反映支配赋值次序。将 pro-Iwahori 双陪集算子写成归一化平均算子乘 iwahoriDegree。支配对角元的归一化算子相乘对应对角元相乘，因而交换。严格支配元乘任一支配元仍严格支配，故对未归一化算子，乘积也仍对应一个匹配指标。选严格支配元 $j_0$。原 Iwahori 特征向量给出了每个待考察空间中的非零向量，而 $j_0$ 的广义特征值是非零的次数乘特征标值。其有限维限制迹是维数乘该广义特征值，故非零。于是把 pro-Iwahori 的局部配对用于弱基变换存在性，得非零上方特征形式及所需弱基变换。最后除以双陪集次数，利用局部范数与归一化绝对值相容，将支配算子的特征值写成由各 $\theta_i\circ\operatorname{Nm}$ 组成的 torusChar。 [支配双陪集的次数归一化](/proof/notes?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean#l29-hecke_dominant_eq_iwahoridegree_smul) · [归一化 Iwahori 算子的乘法](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l333-iwahori_operator_mul) · [存在严格支配方向](/proof/notes?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean#l85-exists_iwahoriheckehom_injective) · [pro-Iwahori 的局部匹配](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeEigenchar.lean#l246-islocalmatching_proiwahori) · [由局部匹配构造弱基变换](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeEigenchar.lean#l151-exists_isweakbasechange_of_matching) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeEigenchar.lean&view=source&end=325#L305)
