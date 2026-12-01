# 堆叠行列式在无穷位的匹配

一侧使用堆叠行列式，另一侧使用正块的成对行列式和负块的行列式幂。紧酉群上的变换律、圆平均与 Fock 极化把两套多项式的积分联系起来。[堆叠行列式的双侧代入](/proof/notes?file=src%2FNew%2FRows%2FStackedDeterminants.lean#l332-twosidedsubst_stackeddetprod)

### L20 blockSigns

以 $f:p\sqcup l\simeq b$ 将坐标分成两块，在第一块赋予符号 $+1$，在第二块赋予符号 $-1$。[Lean 源码 · 定义](/?file=src%2FNew%2FRows%2FRealMatching.lean&view=source&end=20#L18)

### L24 posBlockEmb

将正定酉矩阵 $k$ 在负块添恒等矩阵，并按 $j$ 重编号到混合符号空间。该操作逐位保乘法，得到无穷位群的嵌入。[Lean 源码 · 分块群同态](/?file=src%2FNew%2FRows%2FRealMatching.lean&view=source&end=25#L22)

### L28 posBlockEmb_spec

重编号前矩阵为 $\operatorname{diag}(k,1)$，其逆为 $\operatorname{diag}(k^{-1},1)$。它属于符号分块对角代数，正、负块主子式分别为 $\det k$、$1$。这些性质在 $j$ 重编号后保持。[Lean 源码 · 逆矩阵及两个主子式](/?file=src%2FNew%2FRows%2FRealMatching.lean&view=source&end=31#L27)

### L33 card_neg_blockSigns

$f$ 的第二块与符号为 $-1$ 的指标集一一对应，所以负号数是 $|l|$。[Lean 源码 · 重编号计数](/?file=src%2FNew%2FRows%2FRealMatching.lean&view=source&end=34#L33)

### L38 matchedPoly

记 $d_\tau=|\iota(\tau)|$。在 $\tau$ 位取负负变量块的行列式的 $d_\tau+|n|-2|l|$ 次幂，指数中的减法在自然数中进行。再取每个 $\eta_{\tau k}$ 与正正变量块 $Y_\tau$ 相乘后的行列式。所有这些因子的乘积就是匹配多项式。 [Lean 源码 · 两类行列式的乘积](/?file=src%2FNew%2FRows%2FRealMatching.lean&view=source&end=39#L36)

### L43 posFockVector

先用 $j$ 将变量的指定指标重命名到正块，再按混合符号与正定目标所确定的模型取 Fock 向量。[Lean 源码 · 变量改名和 Fock 映射](/?file=src%2FNew%2FRows%2FRealMatching.lean&view=source&end=44#L41)

### L52 realPairWeil_stackedDetProd

将每个堆叠行列式的上方块改为 $\eta_{\tau k}(k_\tau^{-1})^{\mathsf T}$，再施加 $\Omega(\operatorname{diag}(k,1),u)$。Weil 公式把正块变量变为 $u_\tau^{\mathsf T}X_\tau(k_\tau^{-1})^{\mathsf T}$。堆叠行列式的双侧代入律逐位提出 $(\det u_\tau\det k_\tau^{-1})^{d_\tau}$。权 $\gamma_\tau=|l|-d_\tau$ 在 Weil 标量中补上 $\det u_\tau^{-d_\tau}$，因此只剩 $\prod_\tau(\det k_\tau)^{-d_\tau}$ 乘原 Fock 向量。[Lean 源码 · 代入双侧变换律和权公式](/?file=src%2FNew%2FRows%2FRealMatching.lean&view=source&end=56#L52)

### L61 real_matching

设 $\ell_g$ 是随实点 $g$ 变化的连续线性泛函，满足 $\ell_g(\Omega(x,u)w)=\ell_{gx}(w)$。第二个泛函 $\ell'$ 与 $\ell_x(v)$ 相容，条件是 $\Omega(1,x)v_{Q_0}=v_Q$ 时 $\ell_x(v)=\ell'(Q)$。目标是选一个共同的 $Q_0$，对每个给定 $v$ 再选 $\kappa$，使所有堆叠数据 $\eta$ 满足

$$
\kappa\,\ell_1(v_{P_\eta})=\ell'(Q_\eta).
$$

这里 $P_\eta$ 为正块堆叠多项式，$Q_\eta$ 为 L38。[Lean 源码 · 泛函兼容条件](/?file=src%2FNew%2FRows%2FRealMatching.lean&view=source&end=64#L58)

**先取标准上方块。** 令每个 $\eta^0_{\tau k}$ 等于单位矩阵的前块行，取 $Q_0=Q_{\eta^0}$。对应堆叠行列式按块展开后是补列方块的行列式。记这些补列所在的指标集为 $r$。对 $|z|=1$，在正块用对角元 $z^{-2}$ 和 $z^{-1}$ 分别作用于前、后两部分，在正定一侧统一用 $z^{-1}$，并乘相应的行列式角色因子。对多项式 Fock 向量，这一归一化作用等于给 $r$ 之外的列乘 $z$、保留 $r$ 中的列。对 $\ell_1$ 取圆平均即取 $z=0$ 的值，所以留下的多项式正是将补列集合 $r$ 之外变量置零所得。[Lean 源码 · 对角作用、标准行列式与圆平均](/?file=src%2FNew%2FRows%2FRealMatching.lean&view=source&end=87#L65)

**圆平均产生同一个比例。** 对所有固定于正定一侧紧群的连续泛函，在归一化作用下用 Fock 极化，将紧酉代入的等式与行列式幂配对。配对一边是标准堆叠向量的值乘显式 Fock 系数，另一边是圆平均乘标准行列式幂的正 Fock 范数平方。除以该正数，就得圆平均是泛函在标准堆叠向量上的值乘某个只依赖被平均向量的标量。多项式向量稠密，圆平均连续，以标准向量的取值泛函为生成元的子空间至多一维且是闭的，所以任意 $v$ 也有同一形式的等式，记其比例为 $\kappa$。[Fock 极化引理](/proof/notes?file=src%2FLib%2FClassField%2FHeckeCharacter%2FLevelModulus.lean#l111-fockpairing_polarisation) · [Lean 源码 · 先对多项式验证再用闭性](/?file=src%2FNew%2FRows%2FRealMatching.lean&view=source&end=92#L70)

**由紧酉轨道得到全部数据。** 先取 $\eta=\eta^0 k^{\mathsf T}$，$k$ 为正块的紧酉矩阵。L52 和 $\ell_g$ 的平移关系将左边变到标准向量；右边由 $\ell'$ 的相容性写成同一对角作用下的 $\ell_x(v)$。逐位行列式因子与圆平均的归一化相消，所以所要等式在这个轨道上成立。对一般 $\eta$，在每个矩阵求值点 $z$ 用清列引理，把堆叠行列式写为 $\eta$ 与另一矩阵相乘的行列式乘一个只依赖 $z$ 的标量。于是两边之差是同一个行列式乘积模型上的线性泛函。它在所有 $\eta^0 k^{\mathsf T}$ 上消失，再次使用 Fock 极化，极化式右边为零，左边的行列式幂自配对为正，故它在每个 $\eta$ 上都为零。[堆叠行列式的清列引理](/proof/notes?file=src%2FNew%2FRows%2FStackedDeterminants.lean#l304-exists_det_fromcols) · [Lean 源码 · 比较求值、酉轨道和再次极化](/?file=src%2FNew%2FRows%2FRealMatching.lean&view=source&end=114#L93)

[Lean 源码](/?file=src%2FNew%2FRows%2FRealMatching.lean&view=source&end=113#L61)
