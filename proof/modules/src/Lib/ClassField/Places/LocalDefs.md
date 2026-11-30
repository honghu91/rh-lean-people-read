# 局部赋值、圆分特征与局部 Artin 映射的定义

### L26 IsUniformiser

用乘法赋值来定义一致化元。要求 $K$ 中每个 $x$ 的赋值小于 $1$ 当且仅当其赋值至多为 $\pi$ 的赋值。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalDefs.lean&view=source#L26)

### L29 fixedFieldOf

取 $H$ 作用在 $\Omega$ 上的共同不动元素。因为作用由固定 $K$ 的域自同构给出，这些元素包含 $K$，并对域运算封闭，形成中间域。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalDefs.lean&view=source&end=30#L29)

### L38 cycCharMod

设 $N\ne0$ 且 $\Omega$ 中有足够的 $N$ 次单位根。先把群元素看成 $\Omega$ 的环自同构，再取模 $N$ 圆分特征。若 $\zeta$ 是原始 $N$ 次单位根，其像为 $\zeta^a$，其中 $a\in(\mathbb Z/N\mathbb Z)^\times$。复合时指数相乘，所以这是群同态。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalDefs.lean&view=source&end=39#L38)

### L42 QZChar.toHom

把 $\chi(g)$ 的加法记号改为乘法记号。平凡系数作用下的一次余循环等式为 $\chi(gh)=\chi(g)+\chi(h)$，故它就是群同态。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalDefs.lean&view=source#L42)

### L45 QZChar.ker

取特征对应的群同态的核，即所有满足 $\chi(g)=0$ 的元素所成子群。 [特征给出的群同态](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FLocalDefs.lean#l42-qzchartohom) · [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalDefs.lean&view=source#L45)

### L49 QZChar.abelianLift

目标阿贝尔，故交换子群包含在特征的核中。核是闭的，因为它是离散目标中闭单点的连续逆像，因而还包含交换子群的闭包。由商群泛性质，$\chi$ 因此下降到拓扑阿贝尔化。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalDefs.lean&view=source&end=50#L49)

### L56 DiscreteUnits.ofBase

把 $K^\times$ 的单位沿代数嵌入送入 $\Omega^\times$。群作用与 $K$ 的标量交换，且固定 $1$，所以固定每个来自 $K$ 的元素。故可将单位同态的值域限于不动子群，再写成加法。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalDefs.lean&view=source&end=57#L56)

### L63 residueCard

取 $K$ 上由 $A$ 诱导的赋值环的剩余域，并取其自然数基数。按此基数的约定，无限时取 $0$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalDefs.lean&view=source#L63)

### L67 ordRat

在加法同态 $f:\Omega^\times\to\mathbb Q$ 中使用选择算子。所指定的性质是对任一 $K$ 的一致化元 $\pi$，$\lvert x\rvert_A^n=\lvert\pi\rvert_A^a$ 当且仅当 $n f(x)=a$。在局部假设下由阶的存在性引理验证所选同态的性质。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalDefs.lean&view=source&end=68#L67)

### L72 IsClassOfInv

要求 $b$ 单射。对惯性上平凡的 $\chi$、算术 Frobenius $\phi$ 与整数阶为 $n$ 的不动系数 $w$，再要求循环类满足 $(\chi,w)=n\,b(\chi(\phi))$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalDefs.lean&view=source&end=74#L72)

### L78 classOfInv

用选择算子从加法映射 $\mathbb Q/\mathbb Z$ 到二次上同调中指定一个满足不变量性质的候选。局部域情形由构造给出见证，从而所选映射满足该性质。 [局部 Brauer 不变量对应的类](/proof/notes?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean#l55-islocalgaloisisclassofinv_classofinv) · [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalDefs.lean&view=source#L78)

### L82 IsLocalArtin

将任意 $\chi$ 沿阿贝尔化在 $f(x)$ 处求值，再经取不变量所对应的类的映射，得到一个二次上同调类。要求它等于 $x$ 映入固定系数后所得循环类 $(\chi,x)$ 的相反数。 [从不变量取二次上同调类](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FLocalDefs.lean#l78-classofinv) · [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalDefs.lean&view=source&end=84#L82)

### L92 localArtin

用选择算子在 $K_v^\times$ 到分解群的拓扑阿贝尔化的同态中指定候选。要求预复合 $K^\times\to K_v^\times$ 后满足局部 Artin 性质，底域取分解群的固定域。选定的处在 $v$ 上方时，相应存在性结果保证所选同态满足此性质。 [所选同态满足局部 Artin 关系](/proof/notes?file=src%2FLib%2FClassField%2FLocal%2FArtinMapAtPlace.lean#l50-isplaceoverislocalartin_localartin) · [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalDefs.lean&view=source&end=93#L92)

### L96 placeOver

对谓词 $\operatorname{IsPlaceOver}(A,v)$ 使用选择算子，从 $\Omega$ 的赋值环中取 $v$ 上方的一个处。延拓赋值的存在性保证所选处在 $v$ 上方。 [所选处确实在给定有限位上方](/proof/notes?file=src%2FLib%2FClassField%2FPlaces%2FPlaces.lean#l90-finplaceisplaceover_placeover) · [Lean 源码](/?file=src%2FLib%2FClassField%2FPlaces%2FLocalDefs.lean&view=source#L96)
