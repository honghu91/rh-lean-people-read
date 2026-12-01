# Laurent 多项式、Weyl 交错式与环面取值

设指数为整数向量 $\nu$，把相应 Laurent 单项式记为 $X^\nu$。Weyl 群取为保持符号 $\varepsilon$ 的全体坐标置换。

### L21 Orbital.torusEval

在单位圆坐标 $x=(x_a)$ 上，以 $X^\nu\mapsto\prod_a x_a^{\nu_a}$ 定义取值。所有 $x_a$ 非零，故指数相加对应乘积相乘，线性延拓后给 Laurent 多项式代数到 $\mathbb C$ 的代数同态。 [Lean 源码 · 由单项式上的乘法同态延拓](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=22#L19)

### L25 Orbital.oppositePairs

取正号指标集与负号指标集的笛卡儿积，使每个异号无序对都有唯一的「正号在前」表示。 [Lean 源码 · 两个符号纤维的积](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=25#L24)

### L29 Orbital.alternant

对每个保持符号的置换 $w$，取单项式 $X^{l\circ w}$ 乘置换符号 $\operatorname{sgn}(w)$。将这些项相加得到交错式。 [Lean 源码 · 按置换符号求和](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=29#L27)

### L33 Orbital.IsWeylAntisymm

指数函数 $t(\gamma)$ 反对称，意指每个保持符号的 $w$ 都满足 $t(\gamma\circ w)=\operatorname{sgn}(w)t(\gamma)$。 [Lean 源码 · 对所有保持符号的置换规定变换律](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=33#L31)

### L37 Orbital.leadingMonomials

考虑二元组 $(a,P)$，其中 $X^a$ 的系数为 $1$，$P$ 的支撑指数逐项非负，且其余支撑指数 $\gamma$ 都满足 $\langle l,\gamma\rangle<\langle l,a\rangle$。乘积的指数来自两个支撑指数之和，故仍逐项非负。若至少一个不是各自的最高指数，和的配对严格小于 $\langle l,a+b\rangle$。所以 $X^{a+b}$ 只由两个最高单项式相乘得到，系数仍是 $1$。单位二元组显然满足条件，故这些二元组构成子幺半群。 [Lean 源码 · 支撑和的唯一最高指数](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=41#L35)

### L47 HCParam.rootProd

对满足符号关系 $r(\varepsilon_a,\varepsilon_b)$ 且 $l_b<l_a$ 的每个有序对，取线性因子 $X_a-X_b$。所有这些因子的乘积是按 $l$ 的根次序取向的多项式。 [Lean 源码 · 对选出的根乘线性因子](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=48#L45)

### L52 HCParam.lowerCount

第 $a$ 个坐标计算满足 $r(\varepsilon_a,\varepsilon_b)$ 且 $l_b<l_a$ 的指标 $b$ 的个数。它是根乘积每次都选择第一项 $X_a$ 时所得指数的第 $a$ 项。 [Lean 源码 · 计数给出候选最高指数](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=52#L50)

### L58 Orbital.rootProd_mem_leadingMonomials

设 $o$ 保持 $l$ 的严格顺序。每个根因子 $X_a-X_b$ 中，$\langle o,e_a\rangle=o_a>o_b=\langle o,e_b\rangle$，所以 $X_a$ 为系数 $1$ 的唯一最高项。按最高项对子幺半群乘起来，得到根乘积的唯一最高指数为各个 $e_a$ 的和，其坐标恰为 $\operatorname{lowerCount}$。 [Lean 源码 · 将线性因子的最高项逐个相乘](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=62#L58)

### L64 Orbital.torusEval_rootProd_ne_zero

取值同态将根乘积变成 $\prod(x_a-x_b)$。若 $x$ 单射，涉及的 $a,b$ 不同且坐标值不同，每个因子非零，乘积也非零。 [Lean 源码 · 将非零性归到单个差值](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=65#L64)

### L67 Orbital.alternant_apply

取指数 $\gamma$ 的系数时，一个置换项只有在它保持符号且 $\nu\circ w=\gamma$ 时贡献 $\operatorname{sgn}(w)$。把所有此类贡献相加即得所求。 [Lean 源码 · 展开单项式系数](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=68#L67)

### L72 Orbital.torusEval_alternant

取矩阵 $M_{ab}=x_a^{\nu_b}$ 当 $\varepsilon_a=\varepsilon_b$，其余条目为零。按置换展开 $\det M$。不保持符号的置换含一个零因子，其他置换项为 $\operatorname{sgn}(w)\prod_a x_a^{\nu_{w(a)}}$，正是交错式的环面取值。 [Lean 源码 · 行列式展开选出保持符号的置换](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=73#L70)

### L75 Orbital.continuous_torusEval

每个坐标在单位圆上，取任意整数幂连续。对每个单项式取有限乘积，再对有限支撑求和，因此 Laurent 多项式的环面取值连续。 [Lean 源码 · 有限次连续运算](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source#L75)

### L77 Orbital.eq_of_torusEval_eq

各整数指数的单项式在紧环面上是相互正交的 Fourier 字符，因此线性无关。若两个 Laurent 多项式的取值处处相同，对差的取值用这个线性无关性，得到每个系数都为零。 [Lean 源码 · 用 Fourier 正交性恢复系数](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=78#L77)

### L82 Orbital.denseRange_torusEval

用指数同胚把加法圆环的 Fourier 字符送到单位圆上的整数幂，逐坐标即得到所有 Laurent 单项式。它们的有限线性组合在连续函数的统一范数下稠密，因为 Fourier 字符的线性包稠密。因此 Laurent 多项式取值所形成的子空间也稠密。 [Lean 源码 · 经环面同胚搬运 Fourier 稠密性](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=86#L80)

### L88 Orbital.torusEval_comp_perm

对单项式 $X^\nu$，在 $x\circ w$ 处取值得 $\prod_a x_{w(a)}^{\nu_a}=\prod_b x_b^{\nu_{w^{-1}(b)}}$。因此它等于在 $x$ 处对指数重排后的多项式取值。由线性性对全部多项式成立。 [Lean 源码 · 在单项式的坐标积中重排指标](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=89#L88)

### L91 Orbital.torusEval_comp_eq_mul_iff

重排后的多项式在指数 $\nu$ 的系数为原多项式在 $\nu\circ w$ 的系数。若重排后的取值处处等于原取值乘 $c$，由取值确定多项式，得到 $P_{\nu\circ w}=cP_\nu$。反之若各系数有此关系，两个多项式相等，在环面取值即得原等式。 [Lean 源码 · 通过取值的单射性传递变换律](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=93#L91)

### L95 Orbital.isWeylAntisymm_alternant

在行列式表达式中，用保持符号的 $w$ 重排环面坐标等于重排行，故乘上 $\operatorname{sgn}(w)$。由上一条，该取值的变换律等价于交错式系数的反对称性。 [Lean 源码 · 从置换行列式取得系数反对称性](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=96#L95)

### L103 Orbital.apply_comp_perm_of_conj_invariant

保持符号的置换矩阵既标准酉又与 $J_\varepsilon$ 交换，故在紧子群中。它共轭对角环面元，只重排对角项。由于题设的 $d$ 在每个环面元的共轭类上都给相同的 $f$ 值，原坐标和重排坐标的 $f$ 值相同。 [Lean 源码 · 用置换矩阵实现环面坐标重排](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=106#L100)

### L110 Orbital.torusEval_rootProd_noncompact

假定 $l$ 单射。每对异号指标的根因子按 $l$ 的大小选方向。将此对按正号在前重新记为 $(a,b)$。若 $l_a>l_b$，因子为 $x_a-x_b$。若 $l_a<l_b$，反向需要引出 $-1$。在所有异号对上这样换序，得到正号在前的差积乘各反向符号。 [Lean 源码 · 重索引异号对并提取符号](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=113#L110)

### L115 Orbital.torusEval_rootProd_noncompact_comp

上式的整体符号只依赖 $l$ 与符号组，与 $x$ 无关。若 $w$ 保持符号，$(a,b)\mapsto(w(a),w(b))$ 双射地重排正号在前的异号对，故差积在 $x\mapsto x\circ w$ 下不变。 [Lean 源码 · 对异号对重编指标](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=117#L115)

### L119 Orbital.alternant_coeff_of_isKDominant

记 $\delta_a$ 为同号块中参数小于 $l_a$ 的指标个数。按 $l$ 递增排列每个同号块时，优势权 $\nu$ 和 $\nu'$ 各自非降，$\delta$ 严格递增。所以 $\nu+\delta$ 与 $\nu'+\delta$ 在每个同号块上都严格递增。若保持符号的置换将前者变成后者，它必须保持同号块的严格顺序，只能是单位置换。于是 $\operatorname{alternant}(\nu+\delta)$ 在指数 $\nu'+\delta$ 的系数，当 $\nu'=\nu$ 时为 $1$，其余时为零。 [Lean 源码 · 单位置换是唯一可能的系数贡献](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=125#L119)

### L127 Orbital.exists_sign_isKDominant

若 $\gamma$ 在同号块上有两个相等坐标，交换二者固定 $\gamma$，却使反对称函数变号。因此每个这种函数在 $\gamma$ 处为零，可取 $s=0$ 和优势权 $\nu=0$。否则选保持符号的置换 $w$，将 $\gamma$ 在每个同号块中按 $l$ 递增顺序排为严格递增。坐标是整数，故相邻差至少为 $1$。减去同号秩 $\delta$，得到优势权 $\nu=\gamma\circ w-\delta$。由 $t(\gamma\circ w)=\operatorname{sgn}(w)t(\gamma)$ 及符号平方为 $1$，得到 $t(\gamma)=\operatorname{sgn}(w)t(\nu+\delta)$。 [Lean 源码 · 重复坐标时取零，否则排序并减去同号秩](/?file=src%2FLib%2FDiscreteSeries%2FCharacter%2FLaurentAlternants.lean&view=source&end=139#L127)
