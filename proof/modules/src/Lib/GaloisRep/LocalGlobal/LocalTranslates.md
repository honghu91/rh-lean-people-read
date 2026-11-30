# 分裂处的局部平移与 Hecke 特征

### L19 exists_inf_trivialOn_le

$K_f\setminus H$ 紧，因为 $K_f$ 紧且 $H$ 开。它被各处分量不等于 $1$ 的开集覆盖，因为各处分量全为 $1$ 的元素为恒等。取有限子覆盖，便有有限集 $S$ 使 $K_f\cap G_f.\mathrm{trivialOn}(S)\subset H$，再取满足此条件的包含极小 $S$。

若 $\mathrm{maxCompactAt}(w)\subset H$，令 $S'=S\setminus\{w,\bar w\}$。对 $g\in K_f$ 且在 $S'$ 平凡，用 `Gf.exists_supportedOn_mul_trivialOn` 分解 $g=ab$，其中 $a,b$ 都在 $K_f$，$a$ 支撑于 $w,\bar w$，$b$ 在 $w$ 平凡。由共轭分量关系，$b$ 也在 $\bar w$ 平凡。对 $S'$ 的各点，$a$ 与 $g$ 均平凡，故 $b$ 在整个 $S$ 平凡。于是 $a,b$ 都在 $H$，从而 $g\in H$。由极小性 $S'=S$，即 $w,\bar w$ 都不在 $S$ 中。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean&view=source&end=27#L19)

### L31 hasHeckePolyAt_iff

展开 `HasHeckePolyAt`，将形式空间嵌入右正则表示。球形条件在底层函数上和子空间中相同。嵌入与右平移和标量作用相容，故由 `map_heckeSplit` 也与每个 Hecke 算子相容。利用嵌入的单射性，子空间的特征向量等式等价于底层函数的等式，给出所述刻画，Hecke 多项式仍由同一组标量 $t_j$ 构成。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean&view=source&end=35#L31)

### L39 offPartComap

写 $i_w=\mathrm{atSplit}$。用 $g\mapsto g\,i_w(g_w)^{-1}$ 拉回 $H$。所得元素在 $w,\bar w$ 的分量等于 $1$，其余分量等于 $g$ 的相应分量。支撑在这一对地方的因素与在该对地方平凡的因素交换，所以去掉这一对分量的映射保乘法。取分量、嵌入、取逆和乘法连续，故 $H$ 的原像仍为开子群。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean&view=source&end=41#L39)

### L46 le_span_isSphericalOff

由 `Space.exists_isUnitary_formTranslation` 取使右平移酉的内积。在分裂且 $w,\bar w$ 都不在 $S$ 中的地方，$M$ 中每个形式都被该处极大紧子群固定，因为它包含于假设给出的定水平子群。这些地方在共轭下稳定。结合有限维性与 Hecke 稳定性，`IsUnitary.le_span_hecke_eigenvectors` 使 $M$ 落在共同特征向量的张成空间中。零向量自动落在目标张成空间中。对每个非零共同特征向量，用该处的特征值定义 $P(w)=\mathrm{heckePoly}(q_w,\#n,t_w)$，在其余地方任选 $P(w)$。由 L31，这个向量在规定地方具有 Hecke 多项式 $P(w)$。结合其水平条件即得 `IsSphericalOff`，故每个所需的共同特征向量均在目标张成空间中。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean&view=source&end=53#L46)

### L60 embedAtSplit

先用 $\mathrm{Fin}(\#n)\simeq n$ 对局部矩阵的行列重新编号，再经 $\mathrm{atSplit}$ 将所得矩阵嵌入有限阿代尔群。重编号和分裂处嵌入都保乘法，故复合为群同态。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean&view=source&end=62#L60)

### L66 localFormRep

将权 $\kappa$ 的形式的右平移表示与 L60 的嵌入复合，得到局部矩阵群在同一形式空间上的表示。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean&view=source#L66)

### L74 类型类实例 L74

对任意形式，底层有限阿代尔群中的右稳定子开。L60 的嵌入连续，因为矩阵的重编号和分裂处嵌入连续，故其稳定子的原像是包含恒等的开邻域。每个邻域元素固定底层形式函数，由子类型外延性也固定该表示中的向量。这给出光滑性。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean&view=source&end=75#L74)

### L77 类型类实例 L77

取开子群 $K$，其离开 $w,\bar w$ 的部分固定 $x$，且 $w$ 分量重编号后属于 pro-Iwahori 子群。这是 L39 的开原像与局部分量的开原像之交。在 $x$ 的任一局部平移上，$k\in K$ 的离处分量与局部平移交换且固定 $x$，所以 $k$ 的作用等于其重编号的 $w$ 分量的作用。两个线性作用由 `LinearMap.eqOn_span` 在整个循环张成空间上相同。因此其中被 pro-Iwahori 固定的向量皆被 $K$ 固定。由 `finite_formTranslation_levelSpace`，$K$ 固定空间有限维。所求空间由包含映射嵌入其中，故也有限维。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean&view=source&end=83#L77)

### L85 isUnitary_localFormRep

取全局右平移酉性的正定形式。局部群的每个作用算子是其在 L60 下的像的全局作用算子，故也保持该形式，正定性直接继承。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean&view=source&end=86#L85)

### L91 IsEigenform.of_mem_cyclicSpan

由于 $y\ne0$，其底层形式也非零。把 $w$ 和 $\bar w$ 从 $x$ 的 Hecke 多项式成立的余有限集合中去掉。对余下任一素数范数的地方 $u$，由 L31 得到球形条件与特征值 $t_j$。所有在 $w$ 的局部平移与 $u$ 的极大紧子群交换，亦由 `heckeSplit_comm_of_trivialOn` 与 $u$ 的各 Hecke 算子交换，因为它们在 $u,\bar u$ 平凡。于是每个平移都在球形子空间和原特征值的特征空间中，其张成空间同样如此。$y$ 因而由 L31 有同一 $P(u)$，得到所求特征形式。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean&view=source&end=97#L91)

### L102 hasHeckePolyAt_iff_localFormRep

由 L31 用球形与 Hecke 算子特征值刻画左边。重编号的群同构把局部整数矩阵群送到 $\mathrm{GL}_{\#n}(O_w)$，所以球形恰等价于局部表示的固定条件。对于这些固定向量，重编号保持基本双陪集和它们的示性函数。由沿满射同态比较 Hecke 作用的引理 `heckeFun_comp`，每个 $\mathrm{heckeSplit}$ 的作用等于相应的 $\mathrm{heckeGL}$ 作用。两边因此使用同一组 $t_j$，多项式等式也相同。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean&view=source&end=110#L102)
