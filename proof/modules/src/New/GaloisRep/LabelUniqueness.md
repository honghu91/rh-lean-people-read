# 同一 Hecke 特征系统的本原标签唯一性

从形式的块抛物作用取得局部乘积标签，再用惯性相容性计算附随表示的零化多项式和行列式。这两步给出下面比较标签的输入。[从块抛物作用读出标签](/proof/notes?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FParahoricTypeLabel.lean#l31-hasparahorictypehasproductlabel) · [乘积标签的惯性相容性](/proof/notes?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FLabelCompatibility.lean#l24-attachedislabelledat)

### L13 Data.isEigenform_of_hasHeckePolyAt

设 $f\ne0$，且在所给层外的每个分裂位点有指定 Hecke 多项式。去掉有限个层位点及其共轭后，剩下的剩余域阶为有理素数的位点满足分裂条件。因而这些位点满足所要求的 Hecke 特征方程，连同 $f$ 非零，正是 $\mathrm{IsEigenform}$ 的条件。[Lean 源码 · 证明](/?file=src%2FNew%2FGaloisRep%2FLabelUniqueness.lean&view=source&end=16#L13)

### L23 Data.occurringLabels_subsingleton

设 $L$ 把原主层形式单射送入正定群上的代数形式。对给定 Hecke 特征系统 $p$，假设 $L$ 的像在层外分裂位点有一套共同的球形特征多项式，并在选定位点 $w$ 满足给定的块抛物作用公式。该局部公式的底块扭转字符是 $\psi$，其余对角块的字符 $\chi_l$ 两两不同，且它们和 $\psi$ 的阶均整除 $M_\omega$。

**把两种出现标签传到正定形式。** 设两个本原标签 $c_1,c_2$ 都在 $p$ 部分出现。对每个标签选一个 $p$ 部分的向量，使其局部标签投影非零。单射性使这个信息在 $L$ 后仍可用。块抛物互反给出像的乘积标签

$$
C_i=c_{i,\psi}\prod_l(X-x_{\chi_l})^{t_l},
$$

其中 $c_{i,\psi}$ 是将 $c_i$ 的根乘以命名单位 $x_\psi$ 后的多项式。因为 $x_\psi^{M_\omega}=1$ 且 $M_\omega^2\mid q_w-1$，两个 $c_{i,\psi}$ 仍为次数 $r$ 的本原标签。又 $r>1$，这些不可约因子均避开 $\chi_l$ 给出的底域根，满足乘积标签的前提。两像对同一个特征系统都是非零特征形式。[本原标签的根缩放](/proof/notes?file=src%2FNew%2FTrace%2FBadShare.lean#l35-isprimitivelabelscaleroots) · [Lean 源码 · 构造乘积标签与特征形式](/?file=src%2FNew%2FGaloisRep%2FLabelUniqueness.lean&view=source&end=43#L29)

**在同一惯性矩阵上比较两个标签。** 取辅助素数 $\ell=2$。选定位点在严格大于 $2$ 的有理素数之上，故局部–整体相容定理在该点同时给出零化多项式与行列式公式。由共同的球形特征系统，可选一个附随 Galois 表示用于两种形式。取该点一个驯指数恰为 $1$ 的惯性元素 $s$。将两个 $C_i$ 的根逐一以 $\iota_2\circ T$ 映到 $2$ 进系数域，两所得多项式都零化同一个矩阵 $\rho(s)$，并且其根乘积都等于 $\det\rho(s)$。[驯指数为一的选取](/proof/notes?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FTameExponent.lean#l60-exists_istameexponent) · [Lean 源码 · 应用相容性](/?file=src%2FNew%2FGaloisRep%2FLabelUniqueness.lean&view=source&end=47#L40)

若 $c_{1,\psi}\ne c_{2,\psi}$，两个首一不可约因子没有公共根。矩阵 $\rho(s)$ 的每个特征值是两个零化多项式的公共根，所以只能来自阶整除 $M_\omega$ 的线性因子。于是 $\det(\rho(s))^{M_\omega}=1$。另一方面，从第一种标签给出的行列式公式计算，所有线性因子在 $M_\omega$ 次幂下消去，剩下 $c_{1,\psi}$ 的根乘积的 $M_\omega$ 次幂，再应用单射 $\iota_2\circ T$。该根乘积有阶 $q_w-1>M_\omega$，所以其 $M_\omega$ 次幂不等于 $1$，矛盾。故两缩放后的标签相同，根缩放可逆，再得 $c_1=c_2$。[本原标签根乘积的阶](/proof/notes?file=src%2FNew%2FTrace%2FBadShare.lean#l45-isprimitivelabelisprimitiveroot_prod_roots) · [Lean 源码 · 比较特征根与行列式](/?file=src%2FNew%2FGaloisRep%2FLabelUniqueness.lean&view=source&end=59#L48)

[Lean 源码](/?file=src%2FNew%2FGaloisRep%2FLabelUniqueness.lean&view=source&end=59#L23)
