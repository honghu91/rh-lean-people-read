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

其中 $c_{i,\psi}$ 是把 $c_i$ 的根乘以命名单位 $x_\psi$ 得到的多项式。因 $x_\psi^{M_\omega}=1$ 且 $M_\omega^2\mid q_w-1$，各 $c_{i,\psi}$ 仍为次数 $r$ 的本原标签。又 $r>1$，所以这些不可约多项式不以 $\chi_l$ 的底域取值为根，符合乘积标签的前提。两像都是同一特征系统的非零特征形式。 [本原标签的根缩放](/proof/notes?file=src%2FNew%2FTrace%2FBadShare.lean#l35-isprimitivelabelscaleroots) · [Lean 源码 · 构造乘积标签与特征形式](/?file=src%2FNew%2FGaloisRep%2FLabelUniqueness.lean&view=source&end=43#L29)

**在同一惯性矩阵上比较两个标签。** 取辅助素数 $\ell=2$。选定位点的剩余特征大于 $2$，局部–整体相容性同时给出零化多项式与行列式公式。由共同的球形特征系统，选取一个附随 Galois 表示，可对两种形式应用相容性。取该位一个驯指数恰为 $1$ 的惯性元素 $s$。将两个 $C_i$ 的根逐一以 $\iota_2\circ T$ 映到 $2$ 进系数域，两所得多项式都零化同一矩阵 $\rho(s)$，且根的乘积都等于 $\det\rho(s)$。 [球形特征形式的附随表示](/proof/notes?file=src%2FLib%2FGaloisRep%2FMain%2FSphericalAllRanks.lean#l16-sphericalcompat_std) · [驯指数为一的选取](/proof/notes?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FTameExponent.lean#l60-exists_istameexponent) · [Lean 源码 · 应用相容性](/?file=src%2FNew%2FGaloisRep%2FLabelUniqueness.lean&view=source&end=47#L40)

若 $c_{1,\psi}\ne c_{2,\psi}$，这两个首一不可约多项式没有公共根，而且 $\iota_2\circ T$ 在剩余域的代数闭包的乘法群上单射，所以映过去的根也无重合。矩阵 $\rho(s)$ 的每个特征值是两个零化多项式的公共根，只能来自阶整除 $M_\omega$ 的线性因子，故 $\det(\rho(s))^{M_\omega}=1$。另一方面，用第一种标签的行列式公式，所有线性因子在 $M_\omega$ 次幂下变为 $1$，只剩 $c_{1,\psi}$ 的根乘积的 $M_\omega$ 次幂经 $\iota_2\circ T$ 的像。该根乘积的阶为 $q_w-1>M_\omega$，故其 $M_\omega$ 次幂不为 $1$，矛盾。所以缩放后标签相同，根缩放可逆，得到 $c_1=c_2$。 [位点剩余域阶的整除性和下界](/proof/notes?file=src%2FNew%2FSelmer%2FFitTwists.lean#l155-datadvd_card_resfield_sub_one) · [本原标签根乘积的阶](/proof/notes?file=src%2FNew%2FTrace%2FBadShare.lean#l45-isprimitivelabelisprimitiveroot_prod_roots) · [Lean 源码 · 比较特征根与行列式](/?file=src%2FNew%2FGaloisRep%2FLabelUniqueness.lean&view=source&end=59#L48)

[Lean 源码](/?file=src%2FNew%2FGaloisRep%2FLabelUniqueness.lean&view=source&end=59#L23)
