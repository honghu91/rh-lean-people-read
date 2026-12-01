# 分裂处的局部平移与 Hecke 特征

### L19 exists_inf_trivialOn_le

$K_f\setminus H$ 紧，因为 $K_f$ 紧且 $H$ 开。它被各处分量不等于 $1$ 的开集覆盖，因为各处分量全为 $1$ 的元素为恒等。取有限子覆盖，便有有限集 $S$ 使 $K_f\cap G_f.\mathrm{trivialOn}(S)\subset H$，再取满足此条件的包含极小 $S$。

若 $\mathrm{maxCompactAt}(w)\subset H$，令 $S'=S\setminus\{w,\bar w\}$。取 $g\in K_f$，在 $S'$ 上平凡。分解为 $g=ab$，其中 $a,b\in K_f$，$a$ 支撑于 $w,\bar w$，$b$ 在 $w$ 平凡。有限阿代尔群的共轭分量关系使 $b$ 在 $\bar w$ 也平凡。对 $S'$，因 $a$ 与 $g$ 都平凡，$b$ 也平凡，从而 $b$ 在整个 $S$ 上平凡。于是 $a,b\in H$，故 $g\in H$。由 $S$ 的极小性得 $S'=S$，即 $w,\bar w$ 都不在 $S$ 中。 [分离指定分量的乘积分解](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FLocalComponents.lean#l108-gfexists_supportedon_mul_trivialon) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean&view=source&end=27#L19)

### L31 hasHeckePolyAt_iff

在分裂位点 $w$，把形式空间嵌入右正则表示。嵌入与右平移及标量作用相容，故也与 Hecke 算子相容。由单射性，底层形式有 Hecke 多项式 $P$ 等价于它被 $K_w$ 固定，且每个 $T_{w,j}$ 按标量 $t_j$ 作用，并满足 $P(X)=\sum_{j=0}^{N}(-1)^j q_w^{j(j-1)/2}t_jX^{N-j}$，其中 $N=\#n$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean&view=source&end=35#L31)

### L39 offPartComap

写 $i_w=\mathrm{atSplit}$。用 $g\mapsto g\,i_w(g_w)^{-1}$ 拉回 $H$。所得元素在 $w,\bar w$ 的分量等于 $1$，其余分量等于 $g$ 的相应分量。支撑在这一对地方的因素与在该对地方平凡的因素交换，所以去掉这一对分量的映射保乘法。取分量、嵌入、取逆和乘法连续，故 $H$ 的原像仍为开子群。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean&view=source&end=41#L39)

### L46 le_span_isSphericalOff

设 $M$ 有限维，并被 $K_f$ 中在 $S$ 上平凡的子群固定。取使右平移酉的内积。在 $w,\bar w$ 都不属于 $S$ 的分裂位点，该处极大紧子群包含于上述水平子群，故 $M$ 中形式都球形。这样的位点在共轭下稳定。加上 $M$ 对这些位点的 Hecke 算子稳定，球形谱分解给出一组共同特征向量张成 $M$。对每个非零共同特征向量，用本征值定义 $P(w)=\mathrm{heckePoly}(q_w,\#n,t_w)$，在其他地方任选 $P(w)$。由 Hecke 多项式的刻画，该向量在规定范围具有多项式 $P(w)$，再结合水平条件，便是层外球形本征向量。 [球形共同特征向量的张成性](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean#l106-isunitaryle_span_hecke_eigenvectors) · [Hecke 多项式的刻画](/proof/notes?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean#l31-hasheckepolyat_iff) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean&view=source&end=53#L46)

### L60 embedAtSplit

先用 $\mathrm{Fin}(\#n)\simeq n$ 对局部矩阵的行列重新编号，再经 $\mathrm{atSplit}$ 将所得矩阵嵌入有限阿代尔群。重编号和分裂处嵌入都保乘法，故复合为群同态。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean&view=source&end=62#L60)

### L66 localFormRep

将权 $\kappa$ 的形式的右平移表示与 L60 的嵌入复合，得到局部矩阵群在同一形式空间上的表示。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean&view=source#L66)

### L74 类型类实例 L74

对任意形式，底层有限阿代尔群中的右稳定子开。L60 的嵌入连续，因为矩阵的重编号和分裂处嵌入连续，故其稳定子的原像是包含恒等的开邻域。每个邻域元素固定底层形式函数，由子类型外延性也固定该表示中的向量。这给出光滑性。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean&view=source&end=75#L74)

### L77 类型类实例 L77

取 $K$ 为两个开子群的交。一方要求去掉 $w,\bar w$ 分量后的元素固定 $x$，另一方要求 $w$ 分量重编号后落在 pro-Iwahori 子群。在 $x$ 的局部平移上，$k\in K$ 的离处分量与该平移交换且固定 $x$，故 $k$ 的作用等同其重编号的 $w$ 分量。两个线性作用在生成向量上相同，因而在整个循环张成空间上相同。其中被 pro-Iwahori 固定的向量因此也被 $K$ 固定。全局水平有限维性给 $K$ 固定空间有限维，所求局部固定子空间嵌入其中，故也有限维。 [固定水平的形式空间有限维](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FFormRepresentation.lean#l29-spacefinite_formtranslation_levelspace) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean&view=source&end=83#L77)

### L85 isUnitary_localFormRep

取全局右平移酉性的正定形式。局部群的每个作用算子是其在 L60 下的像的全局作用算子，故也保持该形式，正定性直接继承。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean&view=source&end=86#L85)

### L91 IsEigenform.of_mem_cyclicSpan

若 $x$ 是具有多项式族 $P$ 的本征形式，设 $y$ 是其在 $w$ 的局部平移的线性组合，且 $y\ne0$。从 $x$ 的 Hecke 多项式成立的余有限集合删去 $w,\bar w$。在余下任一素数范数位点 $u$，由多项式刻画取得球形条件和本征值 $t_j$。$w$ 的局部平移在 $u,\bar u$ 平凡，故与该处极大紧子群和 Hecke 算子交换。每个平移都留在同一球形子空间和原本征空间内，线性组合亦然。因此 $y$ 在 $u$ 仍有同一多项式 $P(u)$，从而具有原 Hecke 特征系统。 [不同支撑的平移与 Hecke 算子交换](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean#l51-heckesplit_comm_of_trivialon) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean&view=source&end=97#L91)

### L102 hasHeckePolyAt_iff_localFormRep

先用球形条件与 Hecke 本征值刻画所给多项式。重编号的群同构把局部整数矩阵群送到 $\mathrm{GL}_{\#n}(O_w)$，故球形正是局部表示被此子群固定。对这些固定向量，重编号保持基本双陪集和其示性函数。沿满射同态的 Hecke 比较公式给 $\mathrm{heckeSplit}$ 与相应 $\mathrm{heckeGL}$ 的作用一致。两种表示因而有同样的本征值 $t_j$，给出同一个 Hecke 多项式。 [沿满射同态比较 Hecke 作用](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FHeckeBasic.lean#l72-heckefun_comp) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLocalTranslates.lean&view=source&end=110#L102)
