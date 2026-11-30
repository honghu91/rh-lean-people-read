# 驯惯性指数与标签多项式

### L15 exists_resField_hom

设整环同态 $g$ 消去有限位的素理想。则 $g$ 在同一模素理想的剩余类上取值相同，故沿整环到剩余域的满射唯一因子化。该因子化给出所需的剩余域同态。[Lean 源码 · 证明](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FTameExponent.lean&view=source&end=17#L15)

### L21 IsTameExponent

设 $A$ 在有限位 $w$ 之上，$s$ 属于 $A$ 的惯性群，$Q=q_w^f$ 且 $f>0$。取底域中的 $\pi$，它在 $A$ 处为均匀化元，并取 $z^{Q-1}=\pi$。比值 $s(z)/z$ 是 $(Q-1)$ 次单位根。要求它的剩余值经忠实复字符 $T$ 后等于 $\exp(2\pi ia/(Q-1))$，就称 $a$ 是相应驯指数。剩余同态须消去选定位点的素理想，并延拓底域的剩余映射。 [Lean 源码 · 定义](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FTameExponent.lean&view=source&end=23#L19)

### L30 IsLabelledAt

对每个具有驯指数 $a$ 的惯性元素 $s$，取标签多项式在系数域中的根 $x$，令其对应 $\ell$ 进值为 $\iota_\ell(T(x)^a)$。按重数将这些值作为一个首一多项式的根，要求给定性质 $P$ 对 $s$ 和该多项式成立。 [Lean 源码 · 定义](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FTameExponent.lean&view=source&end=31#L28)

### L36 IsTameExponent.pow_apply_charName

设 $u$ 是局部单位，局部 Artin 像由 $s$ 表示，且 $s$ 的驯指数为 $a$。令 $Q=q_w^f$、$m=(Q-1)/(q_w-1)$。在 $z^{Q-1}=\pi$ 中取 $z^m$，它是 $\pi$ 的一个 $(q_w-1)$ 次根。相应的惯性比值是 $(s(z)/z)^m$。局部 Artin 驯符号公式说明，它在剩余域中的值恰是 $u$ 的剩余值。 [局部 Artin 驯符号公式](/proof/notes?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean#l192-isplaceoverlocalartin_tame_symbol)

写 $x_\chi$ 为 $\chi$ 的命名单位。由驯指数条件，$T$ 在 $s(z)/z$ 的剩余值上是 $a$ 次标准单位根。应用命名字符的幂公式，得到 $\theta_{x_\chi,q_w}$ 在该剩余值的 $m$ 次幂上的值为 $T(x_\chi)^a$。命名字符在底域上等于 $\chi$，因此 $T(x_\chi)^a=\chi(\bar u)$。[命名字符的幂公式](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalInnerProduct.lean#l36-thetachar_apply_pow) · [Lean 源码 · 局部驯符号与命名](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FTameExponent.lean&view=source&end=45#L33)

### L49 IsLabel.root_pow_eq_one

根 $x$ 的首一最小多项式整除标签多项式，故其次数 $d$ 满足 $1\le d\le r$。因标签常数项非零，$x\ne0$。Frobenius 周期公式给出 $x^{q_w^d}=x$，故 $x^{q_w^d-1}=1$。又 $d\mid r!$，所以 $q_w^d-1\mid q_w^{r!}-1$，得到后一指数的单位根条件。[根的 Frobenius 周期](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean#l76-root_pow_card_pow_eq_self_iff) · [Lean 源码 · 证明](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FTameExponent.lean&view=source&end=55#L47)

### L60 exists_isTameExponent

令 $N=q_w^{f!}-1>0$。$N$ 与剩余特征互素。由驯生成元定理选均匀化元 $\pi$ 及其 $N$ 次根 $z$，使惯性生成元 $s_0$ 给出的比值 $s_0(z)/z$ 为本原 $N$ 次根。剩余特征与 $N$ 互素，故约化保持该根的阶。再用忠实字符 $T$ 保阶，可选一个与 $N$ 互素的指数 $j$，使约化后的比值的 $j$ 次幂经 $T$ 成为标准复本原 $N$ 次根。因此 $s_0^j$ 具有驯指数 $1$。 [驯生成元定理](/proof/notes?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean#l234-isplaceoverexists_tamegenerator)

对任一惯性元素 $s$，比值 $s(z)/z$ 的 $N$ 次幂为 $1$，故其约化后经 $T$ 是该标准复根的某个 $a$ 次幂，得到驯指数。若 $s=s_0$，其值有阶 $N$，所以 $a$ 与 $N$ 互素。[Lean 源码 · 构造与保阶](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FTameExponent.lean&view=source&end=79#L57)
