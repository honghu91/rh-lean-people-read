# 特征标对及其扭转幂

## 特征标对的有限性

### L14 Data.finite_pair

一个对由无穷权 $-c$、点 $z$、自守特征标 $\nu$ 及其 tame 部分 $\psi$ 确定。无穷位有限，且每个 $c_\tau\le\lfloor4b\rfloor$，所以权向量 $c$ 只有有限多种。点 $z\in[1,t_D]$ 也只有有限多种。

对每个实际出现的 $c$ 固定一个代表对 $(\nu_c,\psi_c,z_c)$。对任意具有该权的对，$\nu\nu_c^{-1}$ 无穷权为零，驯部分 $\psi\psi_c^{-1}$ 仍支撑在所选位点。因此这个商连同其驯部分属于该固定支集上的有限驯特征标群。原来的对可由 $c,z$ 和这份商数据恢复。由到三个有限集合之积的单射，所有对组成有限集。 [特征标对的定义](/proof/notes?file=src%2FNew%2FSeesaw%2FIndexTypes.lean#l115-datapair) · [固定支集上的驯特征标有限](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FCharacterConjugates.lean#l107-autcharfinite_tamechars) · [Lean 源码 · 按权选择代表并映入有限乘积](/?file=src%2FNew%2FExchange%2FLValueRatio.lean&view=source&end=18#L13)

## 幂的定义及其证明字段

### L22 Data.TameChar.pow

对 tame 特征标 $\vartheta$ 取 $\vartheta^n$，同时对每个局部 $\psi_w$ 取 $n$ 次幂，并沿用原集合 $Q$。无穷权乘以 $n$ 后仍为零，$Q$ 之外的局部值 $1$ 的 $n$ 次幂仍为 $1$。$Q$ 与共轭不交、层范数互素这两条只依赖 $Q$，故沿用原证明。这就验证了新 tame 特征标的各个字段。 [Lean 源码 · 取幂并沿用支集条件](/?file=src%2FNew%2FExchange%2FLValueRatio.lean&view=source&end=23#L20)

### L27 Data.MFoldTwist

在扭转的基础上要求每个 $1\le n\le m$ 都保留分歧集 $Q$，即对每个 $w\in Q$，温和角色 $\psi_w^n$ 仍非平凡。 [Lean 源码 · 幂不会消掉分歧的条件](/?file=src%2FNew%2FExchange%2FLValueRatio.lean&view=source&end=28#L25)

### L32 Data.chainChar

第 $j$ 步的自守特征标取 $\mu_j^0\vartheta^j$，其中 $\mu_j^0$ 是该步原有的提升角色。 [Lean 源码 · 用扭转的相应次幂取得该步角色](/?file=src%2FNew%2FExchange%2FLValueRatio.lean&view=source&end=32#L30)

### L34 Data.instOneTws

平凡扭转的支集 $Q$ 为空，所以每个 $1\le n\le m$ 都没有需要核对的局部非平凡条件。将它连同这个空条件的证明取作 $m$ 重扭转的单位元。 [Lean 源码 · 单位元及空支集条件](/?file=src%2FNew%2FExchange%2FLValueRatio.lean&view=source#L34)

### L36 Data.instCoeTwsTwist

每个 $m$ 重扭转包含一个扭转及其幂的额外条件。向普通扭转的强制转换就是取其中的扭转字段。 [Lean 源码 · 取父结构字段](/?file=src%2FNew%2FExchange%2FLValueRatio.lean&view=source#L36)

### L39 Data.MFoldTwist.powTwist

若 $n\in[1,m]$，先取作为 tame 特征标的 $\vartheta^n$。$m$ 重条件说对每个 $w\in Q$，$\psi_w^n\ne1$。因此这一幂满足普通扭转要求的逐位点非平凡性，可将它连同该证明构造成扭转。 [Lean 源码 · 使用 `pow_ne_one` 字段](/?file=src%2FNew%2FExchange%2FLValueRatio.lean&view=source&end=40#L38)

### L42 Data.twist_one_spec

平凡扭转的构造取自守特征标为 $1$、支集为 $\varnothing$。平凡 $m$ 重扭转的底层扭转也取这个对象。展开两个单位元的定义就得到三条等式。 [Lean 源码 · 展开平凡扭转和底层扭转](/?file=src%2FNew%2FExchange%2FLValueRatio.lean&view=source&end=43#L42)

### L47 Data.Pair.ratio

对符号 $s=\pm1$，扭转比为 $|L^{S\cup Q}(z,(\nu\vartheta^s)^{-1})|/|L^S(z,\nu^{-1})|$，其中 $S$ 是所选位点。两侧都删去 $S$ 及其共轭的 Euler 因子，分子再删去 $Q$ 及其共轭处的因子。所得实数比视为复数。 [扭转比的非零性与实数性](/proof/notes?file=src%2FNew%2FExchange%2FTriangleLevelExponent.lean#l125-datapairratio_ne_zero_and_real) · [Lean 源码 · 扭转比定义](/?file=src%2FNew%2FExchange%2FLValueRatio.lean&view=source&end=48#L45) · [被删的 Euler 因子](/proof/notes?file=src%2FLib%2FClassField%2FHeckeL%2FAutCharLFunction.lean#l51-autcharl)
