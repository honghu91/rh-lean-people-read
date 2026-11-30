# 从单位根比值构造分裂特征标

构造中要在子群上保留一个已知的特征标，同时让它在指定的另一子群上平凡。 [数学证明 · 向可除群延拓并消去指定子群](/proof/notes?file=src%2FLib%2FClassField%2FGreenbergWiles%2FExtendCharacter.lean#l128-exists_monoidhom_extend)

## 特征标在子群上的相容性与延拓

### L19 nonempty_splittingChar

设 $E$ 是满足 StablyUnram 条件的 CM 域。假设对每个单位根 $\xi\in E$，有整单位 $\delta$ 满足 $\xi\bar\delta=\delta$，且 $\prod_v\Phi_v(\delta)=1$。目标是构造连续的单位模 Hecke 特征标 $\upsilon$，在有限部分为整单位的 idèle 上等于无穷端各相位的乘积，并满足 $\upsilon(\bar b)=\upsilon(b)^{-1}$。

令 $I$ 为 $E$ 的 idèle 群，$H$ 为有限部分属于 $\widehat{\mathcal O}_E^\times$ 的开子群，$B$ 为由主 idèle 与所有范数 idèle $b\bar b$ 生成的子群。要在 $H$ 上保留相位特征标

$$
S(x)=\prod_v\frac{x_v}{|x_v|},
$$

同时让新特征标在 $B$ 上平凡，需要证明 $S$ 在 $H\cap B$ 上平凡。 [Lean 源码 · 定义相位与要消去的两个子群](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharExists.lean&view=source&end=28#L14)

取 $yb\bar b\in H\cap B$，其中 $y\in E^\times$。它的有限部分及其共轭都是整单位。两者相除，范数因子消掉，所以 $\bar y/y$ 在每个有限位点都是单位。在所有复嵌入下，它的绝对值也为 $1$。由 Kronecker 的单位根定理，$\bar y/y$ 是单位根。用假设取 $\delta$ 使 $(\bar y/y)\bar\delta=\delta$、$\prod_v\Phi_v(\delta)=1$。则 $a=y\delta$ 固定于共轭，并且 $a b_f\bar b_f$ 仍是有限整单位。 [Lean 源码 · 把共轭比值化为单位根并调整主元](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharExists.lean&view=source&end=34#L28)

已知范数在固定于共轭的有限整单位上满射，于是取有限整单位 $z$，使 $a b_f\bar b_f=z\bar z$。改写成 $a(b_f/z)\overline{(b_f/z)}=1$，由 CM 范数的符号结论，$\prod_v\Phi_v(a)>0$。因为 $\prod_v\Phi_v(\delta)=1$，所以 $\prod_v\Phi_v(y)>0$，即 $S(y)=1$。同时 $b\bar b$ 的无穷分量为正，故 $S(b\bar b)=1$。这就确立了 $S|_{H\cap B}=1$。 [引用引理 · 共轭固定整单位的范数满射](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean#l91-exists_norm_eq_%C3%B4) · [数学证明 · CM 范数等式的符号条件](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FCMNorms.lean#l35-exists_eq_principalidele_mul_norm) · [Lean 源码 · 用范数和符号结论验证相容性](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharExists.lean&view=source&end=38#L33)

因此 $S$ 在 $I/B$ 的子群 $HB/B$ 上给出一个特征标。目标圆群可除，故该特征标可沿子群包含延拓到 $I/B$。拉回 $I$ 得到 $\upsilon$。它在开子群 $H$ 上等于连续函数 $S$，所以在单位元连续，进而处处连续。它在主 idèle 上平凡，因而是 Hecke 特征标。在 $b\bar b$ 上取值 $1$ 给出所需的共轭关系。在 $H$ 上的相位关系已由构造保证。 [Lean 源码 · 用圆群可除性延拓，并在开子群上验证连续性](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharExists.lean&view=source&end=43#L24)

[Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FSplittingCharExists.lean&view=source&end=43#L19)
