# 杯积与 Cartier 对偶

### L21 unitsModule

把 $\Omega^\times$ 写成加法并给离散拓扑，沿用 Galois 作用的线性表示。对每个固定单位，其作为域元素的 Galois 轨道映射局部常值。单位到域元素的映射单射，故单位的轨道映射也局部常值。由于另一个输入（单位）的空间是离散的，逐个单位的连续性等价于联合连续性。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCupProduct.lean&view=source&end=22#L21)

### L24 类型类实例 L24

把目标改写为乘法记号。若 $A$ 有限，则每个加法同态的值都被 $|A|$ 杀掉，对应只可能是有限多个 $|A|$ 次单位根之一。从有限集合到这一有限根集的函数只有有限多个，故所求同态空间有限。源码经乘法记号的等价使用已有的有限性实例。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCupProduct.lean&view=source#L24)

### L26 类型类实例 L26

对正整数 $m$，代数闭性保证每个非零域元素有非零的 $m$ 次根，故在加法记号中乘 $m$ 满射。负整数的情况再取逆，给出对非零整数的可除性。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCupProduct.lean&view=source&end=27#L26)

### L34 pairingAnnihilator

将 $b$ 的第一变量限制到 $L$，再交换两变量，把 $y$ 送到同态 $x\mapsto b(x,y)$。其核恰是对每个 $x\in L$ 都有 $b(x,y)=0$ 的元素集合。取这个核作为消去子群。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCupProduct.lean&view=source&end=35#L34)

### L37 类型类实例 L37

在加法同态空间上直接取离散拓扑。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCupProduct.lean&view=source#L37)

### L39 类型类实例 L39

L37 取的拓扑按定义就是离散拓扑，所需等式由自反性成立。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCupProduct.lean&view=source#L39)

### L43 card_pairingAnnihilator_mul_card

将配对第一变量限制到 $L$，记左右核分别为 $K_L,K_B$，其中 $K_L=L\cap\ker b$，$K_B=L^\perp$。由 $C\cong\mathbb Q/\mathbb Z$，商 $L/K_L$ 单射到 $\operatorname{Hom}(B/K_B,\mathbb Q/\mathbb Z)$，反向也有 $B/K_B$ 到 $L/K_L$ 的对偶的单射。这是因为相关零条件正好定义商掉的核。若其中一侧有限，则由 `card_hom_QZ`，该侧的有理数模整数对偶与该侧同阶，于是另一侧也有限且其阶整除这一侧。交换两侧给出反向整除，故二商同阶。若二商均无限，二者的自然数基数均为 $0$。因此两核的指数总相等。最后用 $|L|=|K_L|[L:K_L]$ 和 $|B|=|K_B|[B:K_B]$，相同的指数因子给出 $|K_B||L|=|B||K_L|$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCupProduct.lean&view=source&end=49#L43)

### L58 cupProduct

对 $x\in Z^1(M)$ 与 $y\in Z^1(N)$ 令 $C(g,h)=b(x(g),g\,y(h))$，其中 $g$ 作用在相应模上。连续性来自两余循环、模作用和离散模间配对的连续性。由等变性，$g C(h,k)=b(gx(h),ghy(k))$。在二余循环等式中展开 $x(gh)=x(g)+g x(h)$ 和 $y(hk)=y(h)+h y(k)$，各项按配对的双加法成对相消。取 $C$ 在 $H^2(W)$ 中的类。代表元对两个输入分别可加，故取类后仍为双加法映射。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCupProduct.lean&view=source&end=60#L58)

### L66 cupProduct_flip

设 $d(g)=-b(x(g),y(g))$。它连续。用一次余循环等式及配对等变性展开 $g\,d(h)-d(gh)+d(g)$，纯 $g$ 项和纯 $h$ 项相消，剩 $b(x(g),g y(h))+b(g x(h),y(g))$。这恰是两种次序的杯积代表元之和。和为上边界，故在 $H^2$ 中互为相反数。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCupProduct.lean&view=source&end=68#L66)

### L76 DiscreteModule.cartierDual

在 $\operatorname{Hom}(M,\Omega^\times)$ 上定义 $g\cdot f$ 为 $m\mapsto g(f(g^{-1}m))$。这仍是加法同态，且对 $f$ 加法线性。由相继作用时逆元次序反转、外部的作用按群乘法复合，得到群作用。给同态空间离散拓扑。对固定 $f$，每个坐标 $m$ 上的作用连续，由 $M$ 有限，只需相交有限多个邻域即可使全部坐标同时不变。故轨道映射连续，进而作用连续。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCupProduct.lean&view=source&end=78#L76)

### L82 DiscreteModule.evalCup

将 L58 用于求值配对 $(f,m)\mapsto f(m)$。由 L76，$(g f)(g m)=g(f(m))$，故配对等变，给出所定义的求值杯积。 [等变配对的杯积构造](/proof/notes?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCupProduct.lean#l58-cupproduct) · [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCupProduct.lean&view=source#L82)

### L88 DiscreteModule.Hom.cartierDualMap

将 $f$ 送到 $f\circ u$，逐点加法和整数倍均与复合交换。因 $u$ 等变，有 $u(g^{-1}m)=g^{-1}u(m)$，代入 L76 的作用式可见这项线性映射也等变，故为对偶模的同态。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCupProduct.lean&view=source&end=89#L88)
