# 互补块的 Cartan 乘积与加权类和

把两种权的向量分别嵌入原空间的两个互补坐标块。先证明两者的张量落进混合 Cartan 嵌入的像，然后用其整数左逆取出乘积。类和部分采用每个双陪集代表的稳定子阶数倒数作为权重。[混合 Cartan 嵌入](/proof/notes?file=src%2FLib%2FGLn%2FDual%2FMixedCartan.lean#l34-nonempty_mixedcartanembedding) · [类积分与加权类和](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l86-classintegral_eq_classsum)

### L20 map_intCast_mul_mulVec

整数到交换环 $R$ 的系数同态保持矩阵乘法中的有限和及乘积。故 $\overline{AB}=\bar A\bar B$，再作用于 $v$，由矩阵向量乘法结合性得 $\overline{AB}v=\bar A(\bar Bv)$。[Lean 源码 · 证明](/?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean&view=source&end=21#L19)

### L23 leftInv_mulVec_mixedCartan

记混合嵌入为 $M$，所选整数左逆为 $L$。由 $LM=I$ 和 L20，映到任意交换环后仍有 $L(Mv)=v$。[Lean 源码 · 证明](/?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean&view=source&end=24#L23)

### L26 norm_schur_mulVec_le

设域 $K$ 的范数是超度量的，矩形矩阵族 $A$ 的每个条目范数至多为 $1$，且两秩符合形状条件。先在赋值整数环内取 $A$，构造该环上的 Schur 矩阵。Schur 矩阵与系数映射相容，所以映回 $K$ 后每个条目仍在单位球内。用超度量矩阵上界得到 $\|S(A)v\|_\infty\le\|v\|_\infty$。[超度量矩阵界](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSubmersionZero.lean#l23-norm_mulvec_le) · [Lean 源码 · 证明](/?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean&view=source&end=28#L26)

### L32 HasColumnsBelow

对于小坐标块 $N$ 和大块 $n$，条件要求 $|N|\le |n|$。小秩和大秩之间的严格中间高度没有列，且矩形 Schur 代换的附加行列式幂为零。这两条合起来要求高度 $|N|\le h<|n|$ 没有列。[Lean 源码 · 定义](/?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean&view=source&end=33#L30)

### L37 cartanProduct

设 $\varepsilon:N\sqcup m\simeq n$ 给出两个互补块，$g$ 为方阵族。以 $g$ 的 $N$ 块列和 $g^{-\mathsf T}$ 的 $m$ 块列分别作 Schur 矩形作用，将结果取张量，再施以混合 Cartan 矩阵的整数左逆。所得向量是 $\mathrm{cartanProduct}_g(y,\eta)$。固定 $g$ 后它对两个输入分别线性。[Lean 源码 · 定义](/?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean&view=source&end=40#L35)

### L42 HasColumnsBelow.schur_mul_schur

矩形 Schur 右乘公式把 $S(A)S(B)$ 变成 $S(AB)$，其中一般情形还有 $B$ 的行列式幂。由 $\mathrm{HasColumnsBelow}$，该指数为零，于是 $S(A)S(B)=S(AB)$。[矩形右乘公式](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FSchurMatrix.lean#l168-schur_mul_right) · [Lean 源码 · 证明](/?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean&view=source&end=44#L42)

### L52 map_cartanProduct

取 $g=I$ 时，两侧矩形矩阵是由 $\varepsilon$ 给出的整数坐标嵌入。Schur 代换、张量和整数左逆均与任何系数同态 $f:\mathbb C\to K$ 相容。逐项应用 $f$，得到 $f(\mathrm{cartanProduct}_I(y,\eta))=\mathrm{cartanProduct}_I(f(y),f(\eta))$，其中对向量逐坐标取 $f$。[Lean 源码 · 证明](/?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean&view=source&end=54#L51)

### L56 mixedCartan_mulVec_cartanProduct

设两个形状均满足相应的 $\mathrm{HasColumnsBelow}$，记 $i_N,i_m$ 为列嵌入矩阵，$M$ 为混合 Cartan 矩阵。需要证明张量 $S_{\kappa_+}(i_N)y\otimes S_{\kappa_-}(i_m)\eta$ 属于 $M$ 的像。张量对 $y,\eta$ 分别线性，由循环评价向量的外延性，只须取 $y=S_{\kappa_+}(u)v_N$、$\eta=S_{\kappa_-}(w)v_m$，其中 $u,w$ 可逆，$v_N,v_m$ 是固定编号的评价向量。[循环评价向量](/proof/notes?file=src%2FLib%2FGLn%2FBranching%2FBranching.lean#l30-polyrepext_schur_weyleval) · [Lean 源码 · 化至循环向量](/?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean&view=source&end=61#L56)

取置换 $p$，把大块的前 $|N|$ 个位置按顺序送入 $N$ 块，其余位置按逆序送入 $m$ 块。令 $g=\operatorname{diag}(u,w^{-\mathsf T})p$，则 $g^{-\mathsf T}=\operatorname{diag}(u^{-\mathsf T},w)p$。大权的固定评价向量在嵌入 $M$ 下为固定评价与逆序评价的张量。分别用 $S_{\kappa_+}(g)$、$S_{\kappa_-}(g^{-\mathsf T})$ 作用，两组实际用到的列就分别落到 $N$ 块和 $m$ 块，且块内顺序为 $v_N,v_m$ 所用的顺序。矩形作用没有附加行列式幂，所以所得正是要求的张量。混合嵌入的等变性说明它仍在 $M$ 的像中。对像内向量使用整数左逆再应用 $M$，恢复原向量，故

$$
M\,\mathrm{cartanProduct}_I(y,\eta)=S_{\kappa_+}(i_N)y\otimes S_{\kappa_-}(i_m)\eta .
$$

[Lean 源码 · 构造互补列并还原张量](/?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean&view=source&end=70#L62)

[Lean 源码](/?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean&view=source&end=70#L56)

### L72 weylRep_cartanProduct

对 L56 的等式应用含 $g,g^{-\mathsf T}$ 的张量作用。由混合嵌入等变性，左端是混合权带行列式扭转的作用再接 $M$。由矩形 Schur 左乘公式，右端是分别用 $g i_N$、$g^{-\mathsf T}i_m$ 作矩形作用再取张量。两边施以 $M$ 的左逆，得到 $\rho_{\mathrm{mix}}(g)\mathrm{cartanProduct}_I(y,\eta)=\mathrm{cartanProduct}_g(y,\eta)$。[Lean 源码 · 证明](/?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean&view=source&end=76#L72)

### L78 weylNormSq_cartanProduct

$M$ 等距，所以乘积的 Gram 范数平方等于 L56 右端张量的 Gram 范数平方。张量内积把它拆为两个因子的范数平方之积。每个列嵌入 $i$ 满足 $i^*i=I$，且相应附加指数为零。矩形 Gram 等式给出 $S(i)^*G_{\mathrm{large}}S(i)=G_{\mathrm{small}}$，故各因子的范数平方就是原输入的范数平方。因此 $\|\mathrm{cartanProduct}_I(y,\eta)\|^2=\|y\|^2\|\eta\|^2$。[矩形 Gram 等式](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean#l36-polyrepschur_conjtranspose_weylgram_schur) · [Lean 源码 · 证明](/?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean&view=source&end=85#L78)

### L95 map_classSum

类和是有限个有理数倍的函数值之和。两个值域都是 $\mathbb Q$ 模，所以加法同态 $L$ 自动保持有理数乘法。将 $L$ 移进和式即得 $L(\mathrm{classSum}(f))=\mathrm{classSum}(L\circ f)$。[Lean 源码 · 证明](/?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean&view=source&end=96#L95)

### L98 classSum_sum

在各双陪集上先对有限族 $f_i$ 求和。稳定子权重对这一和分配，交换两个有限求和得到各 $f_i$ 的类和之和。[Lean 源码 · 证明](/?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean&view=source&end=99#L98)

### L101 classSum_comm

两次类和展开为两个有限的双陪集集合上的双重和。单项系数是两个稳定子阶数倒数的乘积，这两个有理数可交换。调换两重求和次序得到结论。[Lean 源码 · 证明](/?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean&view=source&end=102#L101)

### L104 mul_classSum

在 $\mathbb Q$ 代数中，左乘 $a$ 对有限和分配，并与有理数标量作用交换。逐项左乘即可把 $a$ 移入类和。[Lean 源码 · 证明](/?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean&view=source#L104)

### L106 classSum_mul

右乘 $a$ 同样对有限和分配且保持有理数标量，故类和右乘 $a$ 可逐项移入。[Lean 源码 · 证明](/?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean&view=source#L106)

### L108 smul_classSum_mem

设加法子幺半群 $P$ 包含所有 $f(g)$，且每个稳定子阶数 $a_g$ 都整除自然数 $M$。将类和乘 $M$ 后，对应 $g$ 的项为 $(M/a_g)f(g)$，这里 $M/a_g$ 是自然数。各项均由 $P$ 的自然数倍封闭性属于 $P$，再用加法封闭性取和即可。[Lean 源码 · 证明](/?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean&view=source&end=110#L108)

### L112 classSum_le_card_mul_sq

设对所有 $g$ 有 $\sqrt{f(g)}\le M$。若 $f(g)\le0$，则由平方非负有 $f(g)\le M^2$。若 $f(g)>0$，平方根不等式给出 $M\ge0$，可将两边平方，仍得 $f(g)\le M^2$。每个稳定子阶数至少为 $1$，其倒数 $a_g^{-1}$ 非负且至多为 $1$。于是 $a_g^{-1}f(g)\le a_g^{-1}M^2\le M^2$。对各双陪集代表求和，所得至多为双陪集数乘 $M^2$。 [Lean 源码 · 证明](/?file=src%2FLib%2FGLn%2FDual%2FClassSum.lean&view=source&end=113#L112)
