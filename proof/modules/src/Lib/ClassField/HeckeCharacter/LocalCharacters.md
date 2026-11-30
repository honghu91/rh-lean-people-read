# 行列式特征的局部分量

### L13 upsilonU1_det_of_mem_Kf

将 `upsilonU1_hasWeight` 给出的平凡温和部分代入 `AutChar.HasWeight.apply_det_eq_one`，即得该特征在整紧子群的有限行列式上取值为 $1$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLocalCharacters.lean&view=source&end=14#L13)

### L16 spaceChar_rankTwist

写 $\#n=2r$，则秩扭转为 $\nu\upsilon_{U(1)}^r$。基变换是群同态，且由 `baseChange_upsilonU1`，$\upsilon_{U(1)}$ 的基变换是 $\upsilon^2$。所以展开 `spaceChar` 后所得为 $\nu_{\mathrm{BC}}(\upsilon^2)^r\upsilon^{-2r}=\nu_{\mathrm{BC}}$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLocalCharacters.lean&view=source&end=18#L16) · [基变换公式](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean#l62-weildatabasechange_upsilonu1)

### L20 atPlaces_of_mem_trivialOn

条件 $k\in\mathrm{trivialOn}(n,P)$ 逐处分量要求 $k_w=1$ 对每个 $w\in P$ 成立。`atPlaces` 正是把有限阿代尔矩阵映到这些局部分量上的群同态，逐项比较可得 $\mathrm{atPlaces}(P,k)=1$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLocalCharacters.lean&view=source&end=21#L20)

### L25 localChar_det

在可逆矩阵的行列式上展开 `localChar`，得到各 $w\in P$ 的局部特征值与局部绝对值平方根的 $k$ 次幂相乘。矩阵求行列式与投影到各处可交换，所以这些局部输入是 $\det(g_w)$。由 `detOn_eq_prod`，相应单处伊代尔的积为 $d=\operatorname{detOn}(P,g)$。将 $\xi$ 的局部因子相乘得 $\xi(d)$，将局部绝对值相乘得 $\mathrm{ideleAbs}(d)$。因为这些局部绝对值均为正，乘积的平方根与平方根的乘积相同，整数幂也与乘积交换，得到所求等式。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLocalCharacters.lean&view=source&end=30#L25)

### L32 SplitTameChar.exists_atPlaces_eq

将局部矩阵 $g$ 投影到 $\mathfrak c.S$ 的各处。此有限集与其共轭分离，由 `atSplits_mem_supportedOn` 可把这些分量延拓为所需支撑条件的有限阿代尔酉矩阵 $k$。由 `atPlace_atSplits`，$k$ 在指定各处的分量恰为输入分量。逐处比较给出 $\mathrm{atPlaces}(\mathfrak c.S,k)=g$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLocalCharacters.lean&view=source&end=34#L32)

### L36 SplitTameChar.nu_det_of_mem_Kf

$k\in K_f$ 使其有限行列式整，所以可对 $\operatorname{detFin}(s,k)$ 用 `nu_apply_of_integral`。由于无穷分量为 $1$，只留下 $\mathfrak c.\chi$ 在指定处的分量。取分量的环同态与求行列式交换，故该输入就是 $\mathrm{atPlaces}(\mathfrak c.S,k)$ 的行列式。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLocalCharacters.lean&view=source&end=38#L36)
