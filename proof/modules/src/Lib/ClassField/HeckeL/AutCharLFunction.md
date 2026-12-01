# 模一群特征标的基变换与 Hecke L 函数

设 $E$ 为 CM 域，每个无穷位 $w$ 的两个复嵌入写作 $\Phi_w,\bar\Phi_w$。秩一酉群特征标 $\nu$ 的基变换将 idèle $x$ 映为 $\nu(x/\bar x)$。它的部分 $L$ 函数在位点集 $S$ 及其共轭处去掉 Euler 因子。 [部分 $L$ 函数定义](#l51-autcharl)

基变换在分裂位点的局部单位上由该位点的驯部分给出。分裂特征标限制到 $U(1)$ 后，也可以直接计算权与基变换。 [数学证明 · 局部基变换的取值](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean#l34-autcharhasweightbasechange_finpart_locidele) · [数学证明 · 分裂特征标的基变换](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean#l62-weildatabasechange_upsilonu1)

## 从单位圆型到代数型

### L24 IsHeckeOfType.toAlgebraic

设有限 idèle 特征标 $\psi$ 的单位圆型为 $m(\Phi_w)-m(\bar\Phi_w)$，且 $m(\Phi_w)+m(\bar\Phi_w)=k$ 与 $w$ 无关。令 $\widetilde\psi=\psi|\cdot|_f^{k/2}$。$\psi$ 的核与有限单位 idèle 群的交是开子群，在此处范数因子为 $1$，故 $\widetilde\psi$ 的核开。

要验证主 idèle 条件，对 $x\in E^\times$ 写 $z_w=\Phi_w(x)=r_w u_w$，$r_w=|z_w|$、$|u_w|=1$。由全局乘积公式，$|x|_f^{k/2}=\prod_w r_w^{-k}$。再用 $\psi$ 的型，

$$
\widetilde\psi(x)=\prod_w r_w^{-k}u_w^{-(m(\Phi_w)-m(\bar\Phi_w))}
=\prod_w z_w^{-m(\Phi_w)}\,\bar z_w^{-m(\bar\Phi_w)}.
$$

这就是无穷型 $m$ 所需的主 idèle 等式。 [Lean 源码 · 开核和主 idèle 的证明字段](/?file=src%2FLib%2FClassField%2FHeckeL%2FAutCharLFunction.lean&view=source&end=30#L22)

### L32 IsHeckeOfType.toAlgebraic_locIdele

在仅 $w$ 处有分量 $x$ 的局部 idèle 上，有限范数等于 $|x|_w=q_w^{-v_w(x)}$，其中 $v_w(\pi_w)=1$。因此新增因子是 $(\sqrt{q_w})^{-k v_w(x)}$。将它乘以原特征标在该 idèle 的值，就是源码中的局部公式。 [Lean 源码 · 用局部绝对值展开有限范数](/?file=src%2FLib%2FClassField%2FHeckeL%2FAutCharLFunction.lean&view=source&end=34#L32)

### L40 HeckeChar.isHeckeOfType_finPart

设 Hecke 特征标 $\chi$ 的无穷部分在 $z$ 上等于 $\prod_w(z_w/|z_w|)^{n_w}$。有限 idèle 群在单位元处有开子群邻域基，单位圆在单位元附近有不含非平凡子群的弧。由连续性，可取一个开子群，使有限部分的像落在该弧内，因而其像为 $1$。所以有限部分的核开。对 $x\in E^\times$，Hecke 特征标在主 idèle 上取 $1$。主 idèle 为有限部分和无穷部分的乘积，故有限取值是无穷取值的逆。这两个性质就是型 $n$ 的条件。 [Lean 源码 · 局部平凡性和主 idèle 等式](/?file=src%2FLib%2FClassField%2FHeckeL%2FAutCharLFunction.lean&view=source&end=44#L38)

### L46 WeilData.charUnramifiedAt_upsilon

分裂特征标 $\upsilon$ 在 $w$ 的有限局部值由该处均匀化元的取值按赋值取幂。局部单位的赋值为零，所以均取 $1$，即该局部特征标不分歧。 [Lean 源码 · 在单位上代入零赋值](/?file=src%2FLib%2FClassField%2FHeckeL%2FAutCharLFunction.lean&view=source&end=47#L46)

## 基变换后的型与非零性

### L58 AutChar.HasWeight.baseChange_apply_inf

在无穷位，$z_w/\bar z_w=(z_w/|z_w|)^2$。若 $\nu$ 的权为 $e_w$，将前式代入 $\nu$ 的无穷取值，得到 $\prod_w(z_w/|z_w|)^{2e_w}$。 [Lean 源码 · 在单位圆坐标上将指数加倍](/?file=src%2FLib%2FClassField%2FHeckeL%2FAutCharLFunction.lean&view=source&end=59#L58)

### L63 AutChar.HasWeight.isHeckeOfType

将上一条给出的无穷取值用于 `isHeckeOfType_finPart`。基变换的有限部分因而具有型 $2e$。 [Lean 源码 · 代入型的判据](/?file=src%2FLib%2FClassField%2FHeckeL%2FAutCharLFunction.lean&view=source&end=64#L61)

### L68 AutChar.HasWeight.L_ne_zero

若 $e\ne0$，基变换有限部分的平方具有型 $4e\ne0$，因此该平方为非平凡特征标。集合 $S$ 有限，故其共轭闭包仍有限。于是可应用 Hecke Euler 乘积的非零判据，得删去这些因子后所得的 $L$ 函数在每个实数 $s\ge1$ 处非零。 [非零型排除平凡特征标](/proof/notes?file=src%2FLib%2FClassField%2FHeckeL%2FHeckeContinuation.lean#l49-isheckeoftypene_one) · [Hecke Euler 乘积的非零判据](/proof/notes?file=src%2FLib%2FClassField%2FHeckeL%2FHeckeContinuation.lean#l184-isheckeoftypeeulerprod_ne_zero) · [Lean 源码 · 用非零型排除平方平凡并调用非零判据](/?file=src%2FLib%2FClassField%2FHeckeL%2FAutCharLFunction.lean&view=source&end=69#L66)

### L73 AutChar.HasWeight.charUnramifiedAt

设 $\psi_w$ 和 $\psi_{\bar w}$ 都平凡。把一个局部单位放在 $w$ 处，所得 idèle 记为 $x$。商 $x/\bar x$ 在 $w,\bar w$ 外分量为单位元，在这两处也整可逆。基变换的局部公式将 $\nu$ 在该商上的取值化为相应驯特征标的取值，均为 $1$。所以基变换在 $w$ 处不分歧。 [局部单位上的基变换公式](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharOnU1.lean#l21-autcharhasweightexists_basechange_finpart_locidele) · [Lean 源码 · 对局部单位展开 tame 取值](/?file=src%2FLib%2FClassField%2FHeckeL%2FAutCharLFunction.lean&view=source&end=74#L71)

### L78 AutChar.HasWeight.atUnif_star

共轭把 $w$ 处的均匀化元送到 $\bar w$ 处的一个均匀化元。它与 $\bar w$ 处所选的均匀化元只差局部单位；由不分歧性，这不改变取值。又因 $\nu(\bar x/x)=\nu(x/\bar x)^{-1}$，两处所选均匀化元上的基变换值互为逆。 [Lean 源码 · 共轭局部 idèle 并消去单位差](/?file=src%2FLib%2FClassField%2FHeckeL%2FAutCharLFunction.lean&view=source&end=82#L76)

## 移动到指定的代数型

### L88 AutChar.HasWeight.toAlgebraic

设 $k,j$ 为整数。先取 $\nu(x/\bar x)\upsilon(x)^{-k}$。基变换贡献单位圆指数 $2e_w$，$\upsilon^{-k}$ 贡献 $-k$，所以合成指数为 $2e_w-k$。取 $m(\Phi_w)=j+e_w-k$、$m(\bar\Phi_w)=j-e_w$，则两者的差正好是 $2e_w-k$，和是 $2j-k$。因此用前面的单位圆型到代数型构造，乘有限范数的 $j-k/2$ 次幂，便得到指定无穷型的代数 Hecke 特征标。 [Lean 源码 · 无穷型的和与差及相应构造](/?file=src%2FLib%2FClassField%2FHeckeL%2FAutCharLFunction.lean&view=source&end=91#L86)

### L93 AutChar.HasWeight.charUnramifiedAt_toAlgebraic

在 $w$ 的局部单位上，基变换因 $\psi_w,\psi_{\bar w}$ 平凡而取 $1$；分裂特征标不分歧，其整数幂也取 $1$；有限范数为 $1$。三个因子相乘，所得代数 Hecke 特征标在 $w$ 不分歧。 [Lean 源码 · 逐因子验证局部单位取值](/?file=src%2FLib%2FClassField%2FHeckeL%2FAutCharLFunction.lean&view=source&end=94#L93)

## 删去指定 Euler 因子的 L 函数

### L51 AutChar.L

将 $\nu$ 基变换为 $x\mapsto\nu(x/\bar x)$ 的 Hecke 特征标，再取它的有限部分。用该有限部分构造删去 $S\cup\bar S$ 处因子的 Hecke 系数，再代入 `eulerProd`。 [删去指定因子的 Hecke 系数](/proof/notes?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean#l120-heckecoeff) · [Euler 乘积的定义](/proof/notes?file=src%2FLib%2FClassField%2FHeckeL%2FEulerProduct.lean#l124-eulerprod) · [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeL%2FAutCharLFunction.lean&view=source#L51)
