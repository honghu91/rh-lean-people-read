# 有序驯 Iwahori 特征字符的局部相容性

### L20 IsIwahoriEigen.apply_eq_one_of_principal_unit

设 $u$ 是主单位。把它放在任一对角坐标，其余坐标取 $1$。所得对角元属于主 pro-$p$ Iwahori 群，同时满足占优条件。由向量在该群下不变，相应的平均算子固定向量。由特征方程，这个算子也等于对角特征字符乘向量。向量非零，故特征值为 $1$。主单位的绝对值为 $1$，所以正规化因子为 $1$，得到每个 $\xi_i(u)=1$，以及绝对值与全部 $\xi_i$ 的乘积值为单位元。[Lean 源码 · 证明](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FEigencharCompatibility.lean&view=source&end=24#L20)

### L26 IsIwahoriEigen.char_pow_q_sub_one_eq_one

若 $u$ 是整单位，其剩余值属于大小为 $q_w-1$ 的乘法群。因而 $u^{q_w-1}$ 的剩余值为 $1$，是主单位。将 L20 用于这个幂，得到各局部字符和绝对值在该幂上取 $1$。[Lean 源码 · 证明](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FEigencharCompatibility.lean&view=source&end=29#L26)

### L37 Attached.local_global_of_eigencharacter

设 $r$ 附随于标准正定群的特征形式，且该形式有给定的驯 Iwahori 特征字符 $\xi_i$。假设 $|\xi_i(\varpi)|$ 按 $i$ 弱降。对 $A\mid w$ 的 Weil 元 $s$，设 $s^{-1}$ 的次数为 $k\ge0$，局部 Artin 原像 $x$ 具有赋值 $\operatorname{ord}_w(x)=k$。要得到有限型、权给出的跳跃及零化多项式

$$
\prod_i\bigl(X-\iota_\ell(\xi_i(x))\bigr).
$$

**正次数情形的归纳量。** 先设 $k>0$。将 $x$ 写为单位乘 $\varpi^k$。由 L26，单位的各 $\xi_i$ 值都是单位根，因此 $|\xi_i(x)|=|\xi_i(\varpi)|^k$，次序仍保持。令 $\Xi(y)$ 记录 $|y|_w$ 与全部 $\xi_i(y)$，令 $D=\Xi^{-1}(\langle\Xi(x)\rangle)$。对任意 $y$，可以用 $x$ 的幂校正 $y^k$，使积为局部单位。再取 $q_w-1$ 次幂并用 L26，得到 $y^{k(q_w-1)}\in D$。局部乘法群的该次幂子群有限指数，故 $D$ 有限指数，可对指数归纳。[Lean 源码 · 有限指数与排序](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FEigencharCompatibility.lean&view=source&end=68#L58)

**指数为一。** 此时 $\Xi(y)$ 全落在 $\Xi(x)$ 的循环群中。对均匀化元比较绝对值，得 $k\mid1$，故 $k=1$。对单位比较绝对值，循环幂的指数必须为零，所以各 $\xi_i$ 在全部单位上平凡。

在原向量的循环空间中取相应的指数泛函。指数有序且在单位上平凡，球形向量引理说明该泛函在整紧群的不变子空间上非零。利用酉内积中紧群平均的自伴性，这给出非零的球形平均向量。部分 Hecke 算子的特征值公式在该向量上给出第 $j$ 个球形特征值为 $\xi_i(x)$ 的第 $j$ 个初等对称多项式除以 $q_w^{\binom j2}$。代回 Hecke 多项式，得到的根恰为 $\xi_i(x)$。该向量仍在原循环空间，保留共同的层外 Hecke 系统。应用球形相容性即得三项结论。[Lean 源码 · 球形化与相容性](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FEigencharCompatibility.lean&view=source&end=87#L69)

**降低正指数。** 若指数大于一，从有限阿贝尔商 $E_w^\times/D$ 取一个非平凡的素数阶角色。用它构造相应素数次循环基变换。$x\in D$，所以其 Artin 元 $s$ 落在基变换的子群。基变换的 Iwahori 匹配给出新的特征形式，局部字符为 $\xi_i\circ N$，其中 $N$ 是局部范数。

在新位点取 $s$ 的局部 Artin 原像 $y$。比较原像的赋值，新的正 Weil 次数是旧次数除以剩余次数。局部 Artin 驯符号还说明 $x/N(y)$ 为主单位，故由 L20，$\Xi(N(y))=\Xi(x)$。因此新字符所对应的循环群的原像正是 $N^{-1}(D)$。其商群嵌入原商上所选素数阶角色的核，所以指数严格变小。新特征字符在所用原像上的值仍是原 $\xi_i(x)$，满足排序。应用归纳假设后，用附随表示的基变换下降关系传回有限型、跳跃与同一个零化多项式。[Lean 源码 · 选择循环基变换与降低指数](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FEigencharCompatibility.lean&view=source&end=112#L88)

**次数为零。** 此时 $x$ 是单位。取 $\varpi$ 的局部 Artin 元 $t$，它的逆是一次 Frobenius。正次数结论应用于 $t$，并应用于所有 $st^m$ 和原像 $x\varpi^m$，其中 $m>0$。因而已有有限型及跳跃，另有 $T$ 的根数据 $a_i=\iota_\ell(\xi_i(\varpi))$，以及所有 $ST^m$ 的根数据 $\alpha_i a_i^m$，其中 $\alpha_i=\iota_\ell(\xi_i(x))$。正幂零化的代数引理将这些零化方程推出到 $m=0$。在 $\ell$ 为单位的情形，$S,T$ 就是 Galois 矩阵的相应作用。在 $\ell$ 上方，用同样的引理处理 Weil 对的线性 Frobenius 算子，其乘积和幂由 Weil 次数的加法给出。两种情形都得到所求的 $S$ 的零化式。[正幂零化引理](/proof/notes?file=src%2FLib%2FPadicHodge%2FCharacters%2FUnramifiedPeriods.lean#l19-eval₂_eq_zero_of_pos_pow) · [Lean 源码 · 次数零的推导](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FEigencharCompatibility.lean&view=source&end=57#L43)

[Lean 源码](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FEigencharCompatibility.lean&view=source&end=112#L37)
