# 从块抛物作用读出乘积标签

### L17 HasParahoricType

设 $\iota$ 把原行嵌入零号块。对剩余矩阵为块三角且零号块为 $x$ 的整矩阵 $k$，要求其右平移作用等于

$$
k\cdot f=\left(\prod_l\chi_l(\det k_{l+1,l+1})\right)\psi(\det x)\,F(x).
$$

条件也规定零号块指标恰好是 $\iota$ 的像，使 $x$ 的重编号确定。[Lean 源码 · 定义](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FParahoricTypeLabel.lean&view=source&end=20#L15)

### L24 HasProductLabel

一个乘积标签由秩 $d$ 的标签 $c$、其余块字符 $\chi_l$ 和块大小 $t_l$ 组成。要求 $c\prod_l(X-x_{\chi_l})$ 可分，且 $d+\sum_l t_l$ 等于全秩。对应的有限群字符是 $\Xi_c$ 与各块行列式字符 $\chi_l\circ\det$ 的 Hall 乘积，在大小 $t_l$ 的秩分量上取后者。最后要求此诱导字符的局部加权和作用在 $f$ 上非零，并要求主同余核固定 $f$。[Lean 源码 · 定义](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FParahoricTypeLabel.lean&view=source&end=26#L22)

### L31 HasParahoricType.hasProductLabel

设原块表示为 $\sigma$，向量 $y$ 的标签投影 $e_c y\ne0$，$L$ 是进入函数空间的单射。标签元对不符合基块秩的标签条件的多项式定义为零，因此投影非零推出该标签条件。用 $F(x)=L(\sigma(x)y)$ 描述块抛物作用，设底块字符为 $\psi$，其余块字符 $\chi_l$ 两两不同。将 $c$ 的根按命名单位 $x_\psi$ 缩放，得 $c'$。按单位缩放保持标签条件。由字符命名的单射性，线性因子 $X-x_{\chi_l}$ 彼此不同，再由假设它们的根都避开 $c'$。所以 $c'\prod_l(X-x_{\chi_l})$ 可分。各块按不交纤维划分指标集，故块大小相加等于全秩。 [标签元的定义](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean#l61-labelidem) · [Lean 源码 · 标签与大小条件](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FParahoricTypeLabel.lean&view=source&end=45#L28)

把主同余核元素代入块作用公式，其所有剩余块都是单位阵，所得作用与单位阵在 $f$ 上的作用相同。这个核在整局部群中正规，所以 $f$ 的整局部轨道上的作用经剩余群分解。

假设乘积标签的全群加权和消去 $f$。由诱导的 Frobenius 互反判据，在单位元平移处取对应的抛物子群加权和，也得到零。逐项代入 L17，单位上的字符值模为一，故 $\chi_l$ 的因子和它们在权重中的复共轭相消。底块的字符满足 $\Xi_{c'}(x)=\Xi_c(x)\psi(\det x)$，所以 $\psi$ 也相消。剩下的是抛物矩阵的零号块上的 $\overline{\Xi_c(x)}L(\sigma(x)y)$。抛物子群到零号块的投影满射，且各纤维等大。共同的纤维大小非零，标签元的归一化因子也因投影非零而非零，故整个和是非零常数乘 $L(e_c y)$。由单射性和 $e_c y\ne0$，这个和非零，矛盾。因而全群加权和非零，给出乘积标签。 [行列式扭转](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean#l39-labelchar_mul_det) · [诱导平均的消失判据](/proof/notes?file=src%2FLib%2FLocalGL%2FShintani%2FShintaniLifting.lean#l23-sum_evalgl_prod_eq_zero_iff) · [Lean 源码 · 将平均还原到零号块](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FParahoricTypeLabel.lean&view=source&end=56#L45)

[Lean 源码](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FParahoricTypeLabel.lean&view=source&end=56#L31)
