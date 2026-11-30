# 范数一环面上的自守特征标

设 $E$ 是带 CM 型 $(\Phi_v)_v$ 的 CM 域，$G=U(1)(\mathbb A)=\{u:u\bar u=1\}$。记 $R$ 为 $U(1)(E)$ 在 $G$ 中的像，$K_\varnothing$ 为有限部分处处整的子群。给定有限位点集 $S$，$K_S$ 是其中在 $S$ 上约化为 $1$ 的子群。自守特征标 $\mu$ 是 $G\to\mathrm U(1)$ 的连续同态，在 $R$ 上平凡。说 $\mu$ 具有无穷权 $e=(e_v)_v$ 与驯部分 $\psi=(\psi_w)_w$，是指 $\psi$ 只有有限支撑，且对 $u\in K_\varnothing$ 有

$$
\mu(u)=A_e(u)\prod_w\psi_w(u_w\bmod w),\qquad
A_e(u)=\prod_v u_v^{e_v}.
$$

这里驯部分的乘积只需要取有限个支撑位点。 [自守特征标及权的定义（`HeckeChar.finPart`）](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterDefs.lean#l34-heckecharfinpart) · [自守特征标及权的定义（`divStar`）](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterDefs.lean#l43-divstar) · [自守特征标及权的定义（`coe_divStar`）](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterDefs.lean#l46-coe_divstar) · [自守特征标及权的定义（`AutChar.baseChange`）](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterDefs.lean#l50-autcharbasechange) · [自守特征标及权的定义（`AutChar`）](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterDefs.lean#l27-autchar) · [自守特征标及权的定义（`HeckeChar.atUnif`）](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterDefs.lean#l39-heckecharatunif) · [自守特征标及权的定义（`AutChar.HasWeight`）](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterDefs.lean#l56-autcharhasweight) · [数学证明 · 驯层子群与类群有限性](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterLevels.lean)

## 约化、整范数一元与权的运算

### L18 isUnit_reduceAt_unitary

若 $u\in K_\varnothing$，则其有限部分与共轭均整。由 $u\bar u=1$，前者的逆亦整，所以各局部坐标为整单位。约化是环同态，故 $u_w\bmod w$ 为剩余域的单位。 [Lean 源码 · 约化同态取值于剩余域的单位群](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=19#L18)

### L21 norm_map_unitary

对任一复嵌入 $\phi:E\hookrightarrow\mathbb C$，CM 共轭在嵌入下变成复共轭。于是 $\gamma\bar\gamma=1$ 给出 $|\phi(\gamma)|^2=1$，所以 $|\phi(\gamma)|=1$。 [Lean 源码 · 把范数一元经保持共轭的映射送入复数](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source#L21)

### L23 norm_unitary_fst

对 $u\in G$，等式 $u\bar u=1$ 的无穷分量逐项写为 $u_v\bar u_v=1$。因此每个无穷分量的复绝对值都是 $1$。 [Lean 源码 · 取一个无穷坐标上的等式](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=24#L23)

### L28 pow_torsionOrder_eq_one

设 $\gamma\in\mathcal O_E$ 且 $\gamma\bar\gamma=1$。因为 $\bar\gamma$ 整，$\gamma$ 是整单位。所有复嵌入的绝对值均为 $1$，由 Kronecker 定理，$\gamma$ 属于有限的单位根群 $\mu(E)$。令 $n=|\mu(E)|$，由有限群的阶得到 $\gamma^n=1$。 [Lean 源码 · 先证明属于单位根群，再取群的阶次幂](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=30#L26)

### L32 finprod_tame_eq_prod_reduceU1

若 $\psi_w=1$ 对 $w\notin S$ 成立，且 $u\in K_\varnothing$，每个约化值都是单位。故 $w\notin S$ 的因子都为 $1$，全体有限位点上的有限支撑乘积等于 $\prod_{w\in S}\psi_w(u_w\bmod w)$。 [Lean 源码 · 将乘积限制到包含支撑的有限集](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=34#L32)

### L42 exists_unitary_of_mem_rationalU1

对 $u\in R$，定义给出 $y\in E$，其对角阿代尔是 $u$。对角嵌入与共轭交换，且为单射，所以 $u\bar u=1$ 蕴含 $y\bar y=1$。因此 $y$ 是域中的范数一元。 [Lean 源码 · 用对角嵌入的单射性传回范数一等式](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=44#L42)

### L48 AutChar.eq_of_mem_integralU1

设 $f(u)=g(u)\prod_w\psi_w(u_w\bmod w)$ 在 $K_\varnothing$ 上成立，且 $\psi$ 支撑于 $S$。限制到 $K_S$ 后，$S$ 内的约化值全为 $1$，$S$ 外的特征标平凡。乘积因此等于 $1$，得到 $f(u)=g(u)$。 [Lean 源码 · 在驯层子群上消去全部有限因子](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=50#L48)

### L52 AutChar.HasWeight.one

平凡自守特征标的无穷因子是 $A_0(u)=1$，驯部分处处平凡，支撑可取空集。因此它具有权 $0$ 和驯部分 $1$。 [Lean 源码 · 平凡特征标的权](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source#L52)

### L54 AutChar.HasWeight.mul

若 $\mu,\nu$ 分别具有 $(e,\psi)$ 与 $(e',\psi')$，则 $\psi\psi'$ 的支撑包含在两个有限支撑的并中。对 $u$ 有限处整，乘起两条表达式，利用 $u_v\ne0$ 得 $A_e(u)A_{e'}(u)=A_{e+e'}(u)$，有限因子则逐位相乘。因此 $\mu\nu$ 具有 $(e+e',\psi\psi')$。 [Lean 源码 · 合并支撑并逐项相乘](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=56#L54)

### L58 AutChar.HasWeight.inv

若 $\mu$ 具有 $(e,\psi)$，在有限处整的 $u$ 上取倒数得到 $A_{-e}(u)$ 和各剩余域特征标的倒数 $\psi_w^{-1}(u_w\bmod w)$。逆特征标仍支撑在原来的有限集中，所以 $\mu^{-1}$ 具有 $(-e,\psi^{-1})$。 [Lean 源码 · 对无穷与有限因子分别取逆](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=59#L58)

### L61 AutChar.HasWeight.zpow

对 $n\ge0$，从平凡特征标开始反复使用乘法公式，得到 $\mu^n$ 的权为 $ne$、驯部分为 $\psi^n$。若 $n<0$，把这个推导用于 $\mu^{-1}$ 的 $-n$ 次幂，得出同一公式。 [Lean 源码 · 对整数的非负与负两种构造归纳](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=62#L61)

## 延拓与有限性

### L67 AutChar.exists_hasWeight

设 $\chi:G\to\mathbb C$ 是乘法同态，杀掉 $R$，并在 $K_\varnothing$ 上满足指定的权与驯部分公式，$\psi$ 支撑于 $S$。因为 $\chi(u)\chi(u^{-1})=1$，其值都非零。在 $K_S$ 上有限因子都为 $1$，故 $\chi|_{K_S}=A_e|_{K_S}$。特别地，$\lvert\chi\rvert$ 在 $K_S$ 上恒等于 $1$，也在 $R$ 上恒等于 $1$。 [Lean 源码 · 在驯层子群上化为无穷公式](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=71#L64)

于是 $\lvert\chi\rvert$ 通过 $G/(R K_S)$ 分解。该商群有限，其像在无非平凡有限阶元素的正实乘法群内，故 $\lvert\chi\rvert\equiv1$。另外，$K_S$ 开，而 $A_e$ 在此开子群连续，所以 $\chi$ 在单位元连续，从而处处连续。将值域收缩到单位圆便得到与 $\chi$ 逐点相同、具有指定数据的自守特征标。 [数学证明 · 驯层类群有限](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterLevels.lean#l52-finite_u1_classgroup) · [Lean 源码 · 用有限商群得到单位模，并在开子群上验证连续性](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=74#L67)

### L82 AutChar.exists_hasWeight_of_prod_eq_one

给定权 $e$ 和支撑在 $S$ 的驯部分 $\psi$。在 $K_\varnothing$ 上用公式

$$
\theta(u)=A_e(u)\prod_{w\in S}\psi_w(u_w\bmod w)
$$

定义到 $\mathbb C^\times$ 的同态。$K_\varnothing\cap R$ 的元素来自 $E$ 中的整范数一元。假设保证每个这样的元素在 $\theta$ 下取值 $1$。所以 $\theta$ 可降到 $K_\varnothing R/R$，它是 $G/R$ 的子群。复数乘法群可除，因此此同态可延拓到 $G/R$。拉回得到 $\chi$，它在 $R$ 上平凡，在 $K_\varnothing$ 上的表达式仍为 $\theta$。上一条赋予它单位模与连续性，得到所求自守特征标。 [数学证明 · 到可除群的同态延拓](/proof/notes?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean#l128-exists_monoidhom_extend) · [Lean 源码 · 由整范数一元上的兼容性构造特征标](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=88#L76)

### L92 AutChar.tameChars

取所有具有权 $0$、且驯部分支撑于 $S$ 的二元组 $(\mu,\psi)$。平凡对在其中。若两对在其中，则用逆与乘法公式可知逐项相除后的权仍是 $0$，而驯部分在 $S$ 外仍为 $1$。因此这些二元组构成群。 [Lean 源码 · 用单位元与除法封闭定义群](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=93#L90)

### L97 AutChar.exists_mem_tameChars

设 $\chi$ 是有限商群 $G/(R K_S)$ 的复乘法特征标，先拉回为 $G$ 上的同态。在 $K_\varnothing$ 上，它杀掉 $K_S$。约化映射

$$
r_S:K_\varnothing\longrightarrow\prod_{w\in S}\kappa(w)^\times
$$

以 $K_S$ 为核，故这个限制诱导像 $\operatorname{im}r_S$ 上的同态。由于 $\mathbb C^\times$ 可除，可将它延拓到整个有限直积。把延拓限制到每个因子，得到一族 $\psi_w$。直积中的任一元素都是各坐标元素的乘积，因此延拓值是 $\prod_{w\in S}\psi_w$；在 $S$ 外将 $\psi_w$ 设为平凡。 [Lean 源码 · 通过约化映射的核下降到像，再延拓到直积](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=102#L95)

在 $K_\varnothing$ 上，拉回的 $\chi$ 恰等于该驯乘积，且在 $R$ 上平凡。应用上文的单位模与连续性结论，将它视为权 $0$、驯部分受 $S$ 控制的自守特征标。 [Lean 源码 · 以权零及延拓所得的驯部分登记此特征标](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=104#L101)

[Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=104#L97)

### L107 AutChar.finite_tameChars

权零的 $(\mu,\psi)$ 在 $K_S$ 上的自守特征标值恒为 $1$，所以 $\mu$ 可降为 $G/(R K_S)$ 的特征标。记录这个下降的特征标，以及各 $w\in S$ 的 $\psi_w$。前者决定 $\mu$ 的全部取值，后者和 $S$ 外平凡的条件决定整个 $\psi$，因此记录映射单射。有限群的复乘法特征标只有有限个，因为取值落在阶整除群阶的单位根中。所涉及的局部剩余域单位群也是有限群，而 $S$ 有限，故记录空间有限。 [Lean 源码 · 向有限商群的特征标与有限局部数据的积构造单射](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=110#L106)

## 有限分量的幂、局部范数与复共轭

### L115 AutChar.HasWeight.exists_pow_eq_prod

设 $\mu$ 具有无穷权 $e$ 和驯部分 $\psi$，且 $u\in G$ 的无穷分量恒为 $1$。取有限集 $S$ 包含 $\psi$ 的支撑。令 $n=|G/(R K_S)|>0$，于是 $u^n\in R K_S$。写 $u^n=a b$，其中 $a\in R$，$b\in K_S$。取域中的范数一元 $\gamma$，其对角像为 $a^{-1}$，于是 $b=u^n\gamma$。$b$ 的有限部分为整单位，故各乘法赋值都为 $1$。 [数学证明 · 驯层类群有限](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterLevels.lean#l52-finite_u1_classgroup) · [Lean 源码 · 用有限商群的阶得到分解与整单位](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=121#L115)

由于 $\mu(a)=1$、$b\in K_S$，有 $\mu(u)^n=\mu(b)=A_e(b)$。由 $u$ 的无穷分量条件，$b_v=\Phi_v(\gamma)$，所以

$$
\mu(u)^n=\prod_v\Phi_v(\gamma)^{e_v}.
$$

[Lean 源码 · 取消驯因子并代入无穷坐标](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=121#L117)

### L127 AutChar.HasWeight.norm_padic_eq_prod

设 $\mu$ 具有无穷权 $e$ 和某个驯部分，$u$ 的无穷分量恒为 $1$。给定域嵌入 $\iota:\mathbb C\hookrightarrow\mathbb C_p$。写 $\rho_v=\iota\circ\Phi_v$，令 $x_v$ 表示把 $u$ 的有限阿代尔部分取 $\rho_v$ 所诱导的位点，再应用该嵌入在完备化上的延拓所得的值。从上一条取 $n$ 与 $\gamma$。由于 $u^n\gamma$ 的有限部分各处为单位，在该局部延拓下绝对值为 $1$，即

$$
|x_v|^n|\rho_v(\gamma)|=1.
$$

对幂的公式应用 $\iota$ 和绝对值，就得到

$$
|\iota(\mu(u))|^n
=\prod_v|\rho_v(\gamma)|^{e_v}
=\left(\prod_v|x_v|^{-e_v}\right)^n .
$$

两侧底数正且 $n>0$，取 $n$ 次根得到所需的逐位点乘积。 [局部嵌入延拓到有限阿代尔的定义](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FUnramifiedCharacters.lean#l79-adeleextension) · [引用引理 · 延拓后的绝对值与赋值的关系](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FUnramifiedCharacters.lean#l87-norm_adeleextension_eq_iff) · [Lean 源码 · 对幂等式取 $p$ 进绝对值](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=133#L125)

### L140 AutChar.HasWeight.norm_map_eq_one

设 $\mu$ 具有给定的无穷权及驯部分，$u$ 的无穷分量恒为 $1$。对任意环同态 $\sigma:\mathbb C\to\mathbb C$，在 $\mu(u)^n$ 的公式两侧应用 $\sigma$。$\sigma\circ\Phi_v$ 仍是 $E$ 的复嵌入，故范数一元 $\gamma$ 在它下的绝对值是 $1$。于是 $|\sigma(\mu(u))|^n=1$，由 $n>0$ 得 $|\sigma(\mu(u))|=1$。 [Lean 源码 · 对每个因子使用范数一元在复嵌入下的模](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=143#L138)

### L148 AutChar.HasWeight.exists_conj

设 $\mu$ 具有无穷权 $e$ 和驯部分 $\psi$，且 $\sigma\in\operatorname{Aut}(\mathbb C)$ 与位点置换 $p$ 满足 $\sigma\circ\Phi_v=\Phi_{p(v)}$。令 $e'=e\circ p^{-1}$，$\psi'_w=\sigma\circ\psi_w$。构造乘法同态

$$
\chi(u)=A_{e'}(u)\,\sigma\!\left(\frac{\mu(u)}{A_e(u)}\right).
$$

在域的范数一元 $\gamma$ 上，$\mu(\gamma)=1$，而 $\sigma(A_e(\gamma))=\prod_v\Phi_{p(v)}(\gamma)^{e_v}=A_{e'}(\gamma)$，所以 $\chi$ 杀掉 $R$。 [Lean 源码 · 重新排列无穷因子并核对有理点](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=152#L145)

对 $u\in K_\varnothing$，比值 $\mu(u)/A_e(u)$ 等于驯部分的乘积。应用 $\sigma$ 后只把各局部特征标换成 $\psi'_w$，故 $\chi$ 在 $K_\varnothing$ 上有公式 $A_{e'}(u)\prod_w\psi'_w(u_w\bmod w)$。应用上文的延拓结论得到连续单位模的 $\nu=\chi$。最后，当 $u$ 的无穷分量全为 $1$，两个 $A$ 因子同为 $1$，所以 $\nu(u)=\sigma(\mu(u))$。 [Lean 源码 · 用驯部分公式取得自守特征标并限制到有限分量](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean&view=source&end=154#L148)
