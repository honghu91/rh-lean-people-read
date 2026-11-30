# Hecke 特征的驯模数与行列式极化

### L24 exists_reductionK₀_eq

设 $K_0$ 是标准层。利用 `reduction_surjective`，逐项把 $g$ 抬升为整有限阿代尔矩阵 $M$。对每个 $w\mid\mathfrak m$，$M$ 的 $w$ 分量在剩余域中的像是 $g$ 经 `modulusResidue` 的像，故可逆。由 `isUnit_of_mapMatrix`，该分量本身在局部整数环上可逆。模数各素处与共轭处分离，故可用 `atSplits` 由这些局部矩阵拼成有限酉元素。它只支撑在这些处及其共轭处，且由 `atSplits_mem_Kf` 属于 $K_0$。在每个 $w\mid\mathfrak m$ 上，它的矩阵条目与 $M$ 相同，由 `reduction_congr` 知它归约后的每个条目就是原来的 $g_{ij}$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=32#L24)

### L36 liftMod

从 `exists_reductionK₀_eq` 给出的存在性中选取一个提升。它属于标准层，其支撑和归约等式由所选见证的性质给出。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source#L36)

### L38 reductionK₀_liftMod

按 `liftMod` 的定义，此元素来自 `exists_reductionK₀_eq`。取该存在性结论中的归约等式即得。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=39#L38)

### L41 reductionK₀_surjective

任取目标元素 $g$，以 `liftMod g` 为原像。由 `reductionK₀_liftMod`，其归约正是 $g$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=42#L41)

### L46 Modulus.levelOfSubgroup

先把 $H\subseteq\mathrm{GL}_n(\mathcal O_E/\mathfrak m)$ 沿归约 $K_0\to\mathrm{GL}_n(\mathcal O_E/\mathfrak m)$ 取逆像，再沿 $K_0\hookrightarrow G_f$ 取像。两步都保留子群结构。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=47#L46)

### L49 Modulus.principalLevel_le_levelOfSubgroup

设 $k$ 在 $a$ 的主层中。因为 $a\in\mathfrak m$，其归约为零，故由 `map_eq_one_of_principalLevel`，$k$ 模 $\mathfrak m$ 归约为单位矩阵，属于任何子群 $H$。把 $k$ 视作 $K_0$ 的元素并沿包含映射取像，就得到所需的成员关系。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=51#L49)

### L53 类型类实例 L53

沿 $K_0$ 的包含映射取像，所得子群包含于 $K_0$。模数的绝对范数 $N\mathfrak m$ 属于 $\mathfrak m$；模数非零保证其范数非零。由 `principalLevel_le_levelOfSubgroup`，该子群包含 $N\mathfrak m$ 的主层，而该主层由 `isOpen_principalLevel` 是开子群。包含开子群的子群是其开陪集之并，因此也是开子群。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=55#L53)

### L57 Modulus.stdLevelIndex_levelOfSubgroup

用 $K_0$ 的单射包含映射把该层在 $K_0$ 中的相对指数写成归约下 $H$ 的逆像的指数。由 `reductionK₀_surjective`，归约满射；`index_comap_of_surjective` 于是把这个指数认作 $H$ 在目标群中的指数。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=59#L57)

### L64 Modulus.mem_principalLevel_iff

对 $k\in K_0$，归约等于单位矩阵等价于 $k-1$ 每个条目归约为零。由 `reduction_eq_zero_iff` 与 $\mathfrak m=(a)$，这等价于每个条目在整有限阿代尔环中可被 $a$ 整除，正是主层条件。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=66#L64)

### L70 Modulus.charOfTamePart

在 $\mathcal O_E/\mathfrak m$ 上取 $x\mapsto\prod_{w\mid\mathfrak m}\psi_w(x\bmod w)$。每个归约和局部特征都保乘法及 $1$，所以积也如此。若 $x$ 不可逆，取包含它的极大理想 $M$。把 $M$ 沿商映射拉回得到一个包含 $\mathfrak m$ 的非零极大理想，对应于某个 $w\mid\mathfrak m$。该处的剩余类为零，故其特征因子为零，整个积为零。这给出 `MulChar.mk` 所需的非单位条件。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=74#L70)

### L78 IsTameFor

要求 $\mathfrak m$ 至少有一个素处，并有一族剩余域特征 $\psi_w$，使 $\nu$ 具有权 $e$ 与驯分量 $\psi$。每个 $\psi_w$ 恰在 $w\mid\mathfrak m$ 时非平凡。商环上的 $\chi$ 则由 `Modulus.charOfTamePart` 取这些处的归约特征之积。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=80#L78)

### L82 AutChar.HasWeight.apply_det_eq_charOfTamePart

由 `HasWeight.apply_det_eq_prod`，标准层元素 $k$ 的有限行列式上的值是 $\prod_{w\mid\mathfrak m}\psi_w(\det(k\bmod w))$。可以只在这些处取积，因为处外的 $\psi_w$ 平凡，且各剩余矩阵的行列式是单位。归约保行列式，所以此积正是 `charOfTamePart` 作用在 $\det(k\bmod\mathfrak m)$ 上的值。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=86#L82)

### L88 IsTameFor.inv

沿用原模数，取新的局部族 $(\psi_w^{-1})_w$。由 `HasWeight.inv`，逆特征的权为 $-e$，其驯分量是该局部族。取逆保留非平凡处；用 `charOfTamePart_apply` 展开，局部值的逆之积等于积的逆，故新的商环特征为 $\chi^{-1}$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=90#L88)

### L92 IsTameFor.mul

由 `HasWeight.mul`，$\nu\mu$ 的权为 $e+d$，驯分量逐点是 $\psi_w\cdot 1=\psi_w$。原模数非空、非平凡处恰为其支撑以及 $\chi$ 的乘积公式均直接适用。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=94#L92)

### L96 IsTameFor.apply_det

取 `IsTameFor` 给出的局部族 $\psi$。其支撑条件给出每个 $w\nmid\mathfrak m$ 的 $\psi_w=1$，故可用 `HasWeight.apply_det_eq_charOfTamePart`。再把 `charOfTamePart` 换成定义中的 $\chi$ 即得。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=99#L96)

### L106 pairedDetProd

将各复矩阵 $\eta_{\tau k}$ 的系数经代数映射送入 $S$，与 $Y_\tau$ 相乘形成方阵。取这些方阵的行列式，再对有限的 $(\tau,k)$ 取积。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source#L106)

### L111 fockPairing_polarisation

令 $Z_\tau$ 是通用方阵，$Q(Z)=q((Z_\tau^{\mathsf T}Y_\tau)_\tau)$，为以 $S$ 为系数的多项式。由 `algebraTensorAlgEquiv`，可把 $Q$ 写成有限和 $\sum_l s_l P_l(Z)$，其中 $s_l\in S$、$P_l$ 是复系数多项式。设 $Q_M(Z)=\sum_l M(s_l)P_l(Z)$。复线性保证对任意复矩阵组 $z$，$Q_M(z)=M(q((z_\tau^{\mathsf T}Y_\tau)_\tau))$。假设因而给出 $Q_M(u)=K(u)$ 对所有酉矩阵组成立。由 `PolyRep.zariski_dense_unitary`，两多项式相等。

令 $P(Z)=\prod_{\tau,k}\det(\eta_{\tau k}Z_{\tau,:,r})$，其中 $Z_{\tau,:,r}$ 选取编号为 $r(j)$ 的列。Fock 配对的系数扩张及双线性给出
$$
\langle K,P\rangle_{\mathbb C}
=M\bigl(\langle Q,P\rangle_S\bigr).
$$
由 `fockPairing_linSubst`，可把左参数上的线性代入移到右参数，并使用转置的代入矩阵。具体地，它将右参数中的 $Z_{\tau,c,i}$ 替换为 $\sum_jY_{\tau,c,j}X_{\tau,i,j}$，其中 $X$ 是 $q$ 的通用变量。于是 $Z_{\tau,:,r}$ 被替换为 $Y_\tau X_{\tau,r,:}^{\mathsf T}$。利用行列式乘法与转置不改变行列式，每个因子变为 $\det(\eta_{\tau k}Y_\tau)\det(X_{\tau,r,:})$。对 $(\tau,k)$ 取积并在配对的右参数提出前一类因子的积，得到
$$
\langle K,P\rangle_{\mathbb C}
=M(\operatorname{pairedDetProd}(Y,\eta))\,
\Bigl\langle q,\prod_\tau\operatorname{letterMinor}(\tau,r,\mathrm{id})^{|\iota_\tau|}\Bigr\rangle_{\mathbb C}.
$$
这就是所求等式。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=130#L111)

### L134 prod_places_le_iff

因为 $w$ 是素理想，有限个理想的积包含于 $w$ 当且仅当至少一个因子包含于 $w$。每个 $(u(i))$ 是极大理想，而 $w$ 是真理想，所以该包含等价于两理想相等，即 $u(i)=w$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=135#L134)

### L139 LevelPlaces.levelModulus

以两族素处的理想积记为 $M,Q$，取理想 $M^cQ$（$b$ 真）或 $M^c$（$b$ 假）。各素理想非零，在整数环中有限个非零理想的积和幂也非零。用 `prod_places_le_iff` 与素理想的乘积判据，一个素处理想包含此积时，它在第一族且 $c>0$，或在第二族且 $b$ 真。这里 $c=0$ 的因子是单位理想，$b$ 假时第二因子也是单位理想，均不会贡献素处。两族合在一起满足 `IsConjApart`，所以相应支撑不可能同时含一个处及其共轭。这验证模数的条件。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=142#L139)

### L144 places_levelModulus

默认 $b$ 为真，故理想是 $M^cQ$。对任意素处 $w$，它包含这个积当且仅当它包含 $M^c$ 或 $Q$。因 $c>0$，包含 $M^c$ 等价于包含 $M$。对 $M,Q$ 分别用 `prod_places_le_iff`，得到 $w$ 属于两族的合并像，两个方向都成立。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=146#L144)

### L150 levelResidueAt

由 `places_levelModulus`，$i$ 对应的处确实整除该模数。用这个成员关系定义 `modulusResidue`，即从 $\mathcal O_E/(M^cQ)$ 再归约到该处的剩余域。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=151#L150)

### L155 Modulus.matrix_ext_modulusResidue

矩阵等式逐条目判断。对一对条目选取 $\mathcal O_E$ 中的代表 $a,b$。它们模 $\mathfrak m$ 相同当且仅当 $a-b\in\mathfrak m$。由 $u$ 单射，各素处理想互异，再由给定的乘积等式和 `mem_prod_finPlace_iff`，该条件等价于 $a-b$ 属于每个 $(u(i))$。这又等价于两条目在每个相应剩余域中相同。将等价逐项合并即得。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean&view=source&end=160#L155)
