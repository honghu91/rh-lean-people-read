# 有序驯 Iwahori 特征字符的局部相容性

### L20 IsIwahoriEigen.apply_eq_one_of_principal_unit

设 $u$ 是主单位。在任意一个对角坐标放入 $u$，其余坐标取 $1$。所得对角元属于主 pro-$p$ Iwahori 群且满足占优条件。平均算子固定给定向量，同时由特征方程给出对角特征字符乘向量。向量非零，故特征值为 $1$。主单位绝对值为 $1$，归一化因子因而为 $1$。于是每个 $\xi_i(u)=1$，由绝对值与各字符值组成的元组为单位元。 [Lean 源码 · 证明](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FEigencharCompatibility.lean&view=source&end=24#L20)

### L26 IsIwahoriEigen.char_pow_q_sub_one_eq_one

整单位 $u$ 的剩余值属于大小为 $q_w-1$ 的乘法群，故 $u^{q_w-1}$ 的剩余值为 $1$。把主单位的结论用于这个幂，得到每个局部字符值和绝对值在该幂上都为 $1$。 [字符在主单位上平凡](/proof/notes?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FEigencharCompatibility.lean#l20-isiwahorieigenapply_eq_one_of_principal_unit) · [Lean 源码 · 证明](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FEigencharCompatibility.lean&view=source&end=29#L26)

### L37 Attached.local_global_of_eigencharacter

设 $r$ 附随于标准正定群的特征形式，且该形式有给定的驯 Iwahori 特征字符 $\xi_i$。假设 $|\xi_i(\varpi)|$ 按 $i$ 弱降。对 $A\mid w$ 的 Weil 元 $s$，设 $s^{-1}$ 的次数为 $k\ge0$，局部 Artin 原像 $x$ 具有赋值 $\operatorname{ord}_w(x)=k$。要得到有限型、权给出的跳跃及零化多项式

$$
\prod_i\bigl(X-\iota_\ell(\xi_i(x))\bigr).
$$

**正次数情形的归纳量。** 设 $k>0$。将 $x$ 写成单位乘 $\varpi^k$。整单位在各 $\xi_i$ 下的值为单位根，所以 $|\xi_i(x)|=|\xi_i(\varpi)|^k$，次序仍保持。令 $\Xi(y)$ 记录 $|y|_w$ 与全部 $\xi_i(y)$，令 $D=\Xi^{-1}(\langle\Xi(x)\rangle)$。对任意 $y$，乘以合适的 $x$ 的幂可以使 $y^k$ 变为单位。再取 $q_w-1$ 次幂，得到 $y^{k(q_w-1)}\in D$。局部乘法群的同次幂子群有有限指数，因此可以对 $D$ 的指数归纳。 [单位的字符值阶数](/proof/notes?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FEigencharCompatibility.lean#l26-isiwahorieigenchar_pow_q_sub_one_eq_one) · [局部乘法群的幂子群指数](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FAvatars.lean#l29-index_pow_local_le) · [Lean 源码 · 有限指数与排序](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FEigencharCompatibility.lean&view=source&end=68#L58)

**指数为一。** 此时 $\Xi(y)$ 全落在 $\Xi(x)$ 的循环群中。对均匀化元比较绝对值，得 $k\mid1$，故 $k=1$。对单位比较绝对值，循环幂的指数必须为零，所以各 $\xi_i$ 在全部单位上平凡。

在原向量的循环空间中取指数向量。指数有序且在单位上平凡，球形向量引理说明该向量在整紧群的不变子空间上有非零配对。紧群平均是自伴投影，故该向量的球形平均非零。部分 Hecke 算子的特征值公式给出球形平均的第 $j$ 个球形特征值为 $\xi_i(x)$ 的第 $j$ 个初等对称多项式除以 $q_w^{\binom j2}$。代回 Hecke 多项式，根恰是 $\xi_i(x)$。球形平均仍在原循环空间，保留层外 Hecke 系统。应用球形局部整体相容性，得到有限型、跳跃与零化多项式。 [从有序指数取得非零球形投影](/proof/notes?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean#l32-isexponenteq_zero_of_eq_zero_on_spherical) · [球形局部整体相容性](/proof/notes?file=src%2FLib%2FGaloisRep%2FMain%2FSphericalAllRanks.lean#l16-sphericalcompat_std) · [Lean 源码 · 球形化与相容性](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FEigencharCompatibility.lean&view=source&end=87#L69)

**降低正指数。** 若指数大于一，从有限阿贝尔商 $E_w^\times/D$ 取一个非平凡的素数阶角色。用它构造相应素数次循环基变换。$x\in D$，所以其 Artin 元 $s$ 落在基变换的子群。基变换的 Iwahori 匹配给出新的特征形式，局部字符为 $\xi_i\circ N$，其中 $N$ 是局部范数。

在新位点取 $s$ 的局部 Artin 原像 $y$。比较赋值得到新的正 Weil 次数是旧次数除以剩余次数。局部 Artin 驯符号说明 $x/N(y)$ 为主单位，故 $\Xi(N(y))=\Xi(x)$。新字符所对应的循环群的原像就是 $N^{-1}(D)$，其商借范数映入原商上所选素数阶角色的核，故指数严格变小。新字符在所选原像上的值仍为原 $\xi_i(x)$，保留排序。应用归纳假设后，借附随表示的基变换下降传回有限型、跳跃及同一零化多项式。 [由局部字符构造基变换](/proof/notes?file=src%2FLib%2FGaloisRep%2FMain%2FAttachedDeterminant.lean#l90-exists_step_of_local_char) · [Iwahori 特征形式的基变换](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangeEigenchar.lean#l305-exists_basechange_isiwahorieigen) · [附随表示的基变换下降](/proof/notes?file=src%2FLib%2FGaloisRep%2FMain%2FAttachedDeterminant.lean#l202-isweakbasechangeexists_attached_descent) · [Lean 源码 · 选择循环基变换与降低指数](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FEigencharCompatibility.lean&view=source&end=112#L88)

**次数为零。** 此时 $x$ 是单位。取 $\varpi$ 的局部 Artin 元 $t$，它的逆是一次 Frobenius。正次数结论应用于 $t$，并应用于所有 $st^m$ 和原像 $x\varpi^m$，其中 $m>0$。因而已有有限型及跳跃，另有 $T$ 的根数据 $a_i=\iota_\ell(\xi_i(\varpi))$，以及所有 $ST^m$ 的根数据 $\alpha_i a_i^m$，其中 $\alpha_i=\iota_\ell(\xi_i(x))$。正幂零化的代数引理将这些零化方程推出到 $m=0$。在 $\ell$ 为单位的情形，$S,T$ 就是 Galois 矩阵的相应作用。在 $\ell$ 上方，用同样的引理处理 Weil 对的线性 Frobenius 算子，其乘积和幂由 Weil 次数的加法给出。两种情形都得到所求的 $S$ 的零化式。[正幂零化引理](/proof/notes?file=src%2FLib%2FPadicHodge%2FCharacters%2FUnramifiedPeriods.lean#l19-eval₂_eq_zero_of_pos_pow) · [Lean 源码 · 次数零的推导](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FEigencharCompatibility.lean&view=source&end=57#L43)

[Lean 源码](/?file=src%2FLib%2FGaloisRep%2FLocalGlobal%2FEigencharCompatibility.lean&view=source&end=112#L37)
