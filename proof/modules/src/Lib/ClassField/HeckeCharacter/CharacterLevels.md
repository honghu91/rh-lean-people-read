# 范数一环面的驯层与有限类群

写 $G=U(1)(\mathbb A)$，$R$ 为域中范数一元的对角像。对有限位点集 $S$，$K_S$ 由有限部分处处整、且在每个 $w\in S$ 约化为 $1$ 的 $u\in G$ 组成。位于 $G$ 保证整的有限坐标都是单位。驯层类群 $G/(R K_S)$ 的有限性是构造自守特征标和控制其有限分量的共同前提。 [有理点与驯层子群（`integralU1`）](#l22-integralu1) · [有理点与驯层子群（`rationalU1`）](#l17-rationalu1) · [数学证明 · 自守特征标的延拓和有限分量](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean)

这里的有限性来自有限 idèle 群中一个开子群的有限指数。 [数学证明 · 有限指数如何分成三步](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean#l74-finiteindex_idele_subgroup_of_isopen)

## 子群和约化映射

### L22 integralU1

单位元的有限部分整且处处约化为 $1$。若 $u,v$ 满足驯层条件，则 $uv^{-1}=u\bar v$ 的有限部分仍整。对 $w\in S$，因 $v_w$ 是整单位，约化 $v_w^{-1}$ 得到 $1^{-1}=1$；约化 $u_wv_w^{-1}$ 也得到 $1$。因此单位元与取商封闭给出子群 $K_S$。 [Lean 源码 · 用共轭表达逆元并验证取商封闭](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterLevels.lean&view=source&end=27#L20)

### L29 isOpen_integralU1

有限部分处处整是一个开条件，因为 $\widehat{\mathcal O}_E$ 在有限阿代尔中开。对 $w\in S$，约化为 $1$ 等价于 $v_w(u_w-1)<1$，其中 $v_w$ 是乘法赋值。每个条件是连续坐标映射下开球的原像。由于 $S$ 有限，与处处整的条件取交后仍开，拉回至 $G$ 就得到 $K_S$ 开。 [Lean 源码 · 将约化条件写成局部开球并取有限交](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterLevels.lean&view=source&end=32#L29)

### L34 mem_integralU1_of_snd_eq_one

若 $u$ 的有限部分恒为 $1$，则它处处整，在每个 $w\in S$ 的约化都等于 $1$。因此 $u\in K_S$，无穷部分可以任取满足范数一的值。 [Lean 源码 · 对有限部分为 $1$ 验证驯层条件](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterLevels.lean&view=source&end=35#L34)

### L41 exists_divStar

取 $u\in G$ 的有限部分 $u_f$。它满足 $u_f\overline{u_f}=1$，即相对 CM 固定域的二次范数为 $1$。有限 idèle 的 Hilbert 90 给出可逆有限阿代尔 $y$，使 $u_f\bar y=y$，亦即 $u_f=y/\bar y$。以无穷部分恒为 $1$ 将 $y$ 视为全 idèle，则 $u/(y/\bar y)$ 的有限部分恒为 $1$。 [数学证明 · 有限 idèle 的 Hilbert 90](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FIdeleHilbert90.lean#l166-hilbert90_finite_idele) · [Lean 源码 · 把范数一条件送入 Hilbert 90](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterLevels.lean&view=source&end=44#L39)

### L48 reduceU1

若 $u\in K_\varnothing$，其有限部分及逆元均处处整。对固定 $w$，约化这两个元素的乘积 $1$ 得到两个互逆的剩余类。因此 $u_w\bmod w$ 取值在 $\kappa(w)^\times$，并保乘法，给出约化同态 $K_\varnothing\to\kappa(w)^\times$。 [Lean 源码 · 将约化环同态限制到单位群](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterLevels.lean&view=source&end=49#L46)

## 类群的有限性

### L52 finite_u1_classGroup

定义 $F:\mathbb A_{E,f}^\times\to G$，为把有限 idèle $y$ 赋予无穷分量 $1$ 后取 $y/\bar y$。令 $H=F^{-1}(R K_S)$。因为 $K_S$ 开，$R K_S$ 是 $K_S$ 的平移的并，故开。又 $F$ 连续，所以 $H$ 是开子群。 [Lean 源码 · 构造有限 idèle 群中的开原像](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterLevels.lean&view=source&end=55#L51)

给定 $z\in E^\times$，有限主 idèle $z_f$ 在 $F$ 下的有限部分为 $(z/\bar z)_f$，与有理点 $z/\bar z\in R$ 的有限部分相同。将两者相除，有限部分恒为 $1$，所以其商属于 $K_S$。因此 $F(z_f)\in R K_S$，即 $H$ 包含主 idèle。有限 idèle 的开子群指数引理给出 $[\mathbb A_{E,f}^\times:H]<\infty$。 [引用引理 · 含全正主 idèle 的开子群具有有限指数](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FAdeleNorm.lean#l74-finiteindex_idele_subgroup_of_isopen) · [Lean 源码 · 核对主 idèle 在原像中](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterLevels.lean&view=source&end=57#L53)

有限 Hilbert 90 表明对任意 $u\in G$，有 $y$ 使 $u/F(y)$ 的有限部分恒为 $1$，因而 $u/F(y)\in K_S$。这说明 $\mathbb A_{E,f}^\times/H\to G/(R K_S)$ 满射。源商群有限，故目标类群有限。 [数学证明 · 取得相同有限分量的 $F(y)$](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterLevels.lean#l41-exists_divstar) · [Lean 源码 · 从有限商群满射到驯层类群](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterLevels.lean&view=source&end=59#L58)

[Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterLevels.lean&view=source&end=59#L52)

## 范数一环面的有理点

### L17 rationalU1

把对角像 $\operatorname{im}(E\to\mathbb A_E)$ 拉回到范数一阿代尔群。它包含单位元并对乘法封闭。范数一元素的逆为其共轭，而对角嵌入与共轭交换，故也对取逆封闭。 [Lean 源码](/?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterLevels.lean&view=source&end=18#L17)
