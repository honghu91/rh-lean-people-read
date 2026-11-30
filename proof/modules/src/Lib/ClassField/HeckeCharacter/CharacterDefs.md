# 自守特征标、Hecke 特征标与基变换

设 $E$ 为 CM 域。Hecke 特征标是全 idèle 群上在主 idèle 处取值 $1$ 的连续单位圆值特征标。这里的自守特征标是 $U(1)(\mathbb A)$ 上在域中范数一元的对角像处取值 $1$ 的连续单位圆值特征标。 [两类群的定义（`charsTrivialOnRat`）](#l18-charstrivialonrat) · [两类群的定义（`HeckeChar`）](#l23-heckechar) · [两类群的定义（`AutChar`）](#l27-autchar)

## 特征标的运算与基变换

### L14 circleChar_inv_apply

特征标群的逆按函数值逐点取逆。因此对任意 $x$，有 $\chi^{-1}(x)=\chi(x)^{-1}$。 [Lean 源码 · 逐点逆的定义等式](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterDefs.lean&view=source#L14)

### L18 charsTrivialOnRat

固定 $f:G\to\mathbb A_E$，考察在所有满足 $f(x)$ 来自域 $E$ 的 $x$ 处取值 $1$ 的连续特征标。平凡特征标满足条件，两条特征标在这些 $x$ 处的乘积值为 $1\cdot1$，逆特征标的值为 $1^{-1}$。因此条件定义一个子群。 [Lean 源码 · 平凡性条件对单位、乘法和逆封闭](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterDefs.lean&view=source&end=19#L16)

### L34 HeckeChar.finPart

把有限 idèle $y$ 加上恒为 $1$ 的无穷分量，得到全 idèle $\tilde y$。定义 $\chi_f(y)=\chi(\tilde y)$，把单位圆按自然包含看成 $\mathbb C^\times$ 的子群。有限到全 idèle 的包含与此值域包含都保乘法，所以取有限部分也是特征标群之间的乘法同态。 [Lean 源码 · 复合有限 idèle 的包含并取单位值](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterDefs.lean&view=source&end=35#L32)

### L43 divStar

在带连续乘法与连续对合的交换拓扑幺半群 $R$ 中，取单位 $x$，令 $z=x/\bar x$。其共轭为 $\bar x/x$，所以 $z\bar z=1$。于是 $x\mapsto z$ 的像在范数一群内。交换性给出 $(xy)/\overline{xy}=(x/\bar x)(y/\bar y)$。乘法、对合与单位群上的取逆均连续，因此该映射是连续同态。 [Lean 源码 · 从单位群构造连续的共轭比值映射](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterDefs.lean&view=source&end=44#L41)

### L46 coe_divStar

按定义，比值映射的底层元素是 $x\overline{x^{-1}}$，等于 $x/\bar x$。 [Lean 源码 · 展开比值映射](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterDefs.lean&view=source#L46)

### L50 AutChar.baseChange

给定自守特征标 $\mu$，定义 $\operatorname{BC}(\mu)(x)=\mu(x/\bar x)$。由连续的共轭比值同态，这也是连续的单位圆值同态。若 $x$ 是 $y\in E^\times$ 的主伊代尔，由对角嵌入与共轭、取逆交换，可知 $x/\bar x$ 是 $y/\bar y$ 的对角像。后者范数为 $1$，故 $\mu(x/\bar x)=1$，满足 Hecke 特征标条件。该构造逐点与特征标乘法相容，所以 $\operatorname{BC}$ 本身是同态。 [连续的共轭比值同态](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterDefs.lean#l43-divstar) · [Lean 源码 · 通过共轭比值定义基变换并检查主 idèle](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterDefs.lean&view=source&end=52#L48)

## 特征标的取值与权

### L23 HeckeChar

在全伊代尔群取连续圆值特征，并沿 `charsTrivialOnRat` 施加在主伊代尔上取 $1$ 的条件。这就是单位型 Hecke 特征群。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterDefs.lean&view=source#L23)

### L27 AutChar

在范数一的阿代尔群上取连续圆值特征。用 L18 对其底层阿代尔应用来自 $E$ 的条件，得到在有理点上平凡的特征群。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterDefs.lean&view=source#L27)

### L39 HeckeChar.atUnif

把 $w$ 的选定一致化元嵌为只在 $w$ 可能非平凡的有限伊代尔，在 L34 的有限部分上取值，再取复数值。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterDefs.lean&view=source#L39)

### L56 AutChar.HasWeight

该类型类规定只有有限多个剩余域特征 $\psi_w$ 非平凡。对有限分量积分的范数一阿代尔 $u$，规定 $\mu(u)$ 是无穷处各 $u_v$ 的 $e(v)$ 次幂之积，乘上各有限处对剩余类施加 $\psi_w$ 的有限乘积。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterDefs.lean&view=source&end=59#L56)
