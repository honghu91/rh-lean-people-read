# 无穷位框架如何控制酉矩阵的范数

固定规范化酉群 $G_1$。记 $J=J_1$ 为 Gram 矩阵，$\mathcal U_0$ 为固定框架的幺幂子群，$\mathcal H$ 为作用在中间正定块上的酉群。框架 $F=(e_0,\ldots,e_{o-1},z)$ 的移动向量记为 $F_a(y)=y^{-1}f_a$。所有向量范数与算子范数都取标准 Euclidean 范数。 [规范化框架与 Gram 矩阵](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean#l22-shapeg%E2%82%81 "从这组定义或引理的第一条中文小节开始")

对框架作 Gram–Schmidt 时，先把上三角变换提升到全空间，再用固定框架的幺幂子群指定对偶列。 [数学证明 · 提升上三角框架矩阵](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean#l189-liftunitri) · [数学证明 · 由配对条件构造指定的对偶列](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean#l217-exists_mul_unipotentof_dualcols_eq)

### L12 continuous_frameVector

$y\mapsto y^{-1}$ 在酉群连续，应用到固定向量 $f_a$ 也连续，所以 $F_a(y)$ 连续。 [Lean 源码 · 逆矩阵作用在固定列上的连续性](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=13#L12)

### L15 frameVector_mul

$\mathcal U_0$ 与 $\mathcal H$ 都逐个固定框架，因此它们生成的子群也逐个固定。若 $s$ 在该子群，则 $s^{-1}f_a=f_a$，于是 $F_a(sy)=y^{-1}s^{-1}f_a=F_a(y)$。 [Lean 源码 · 固定条件对生成子群成立](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=17#L15)

### L19 frameVector_eq_sum

对 $s\in\mathcal U$，记 $M(s)$ 为它在框架上的矩阵。由 $sf_a=\sum_b M(s)_{ba}f_b$，左乘 $(sy)^{-1}$，得到

$$
F_a(y)=\sum_b M(s)_{ba}F_b(sy).
$$

[Lean 源码 · 按幺幂元的框架列展开](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=23#L19)

### L25 norm_frameVector_le

$f_a$ 是 Euclidean 单位向量，所以 $\|F_a(y)\|\le\|y^{-1}\|$. 又 $y^{-1}=Jy^*J$，$J$ 是 Euclidean 酉矩阵，故 $\|y^{-1}\|=\|y\|$。 [Lean 源码 · 对单一列应用算子范数](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=26#L25)

### L28 norm_sum_le_mul_norm_sum_frameVector

令 $w=\sum_a c_aF_{e(a)}(y)$，则 $(sy)w=\sum_a c_a s f_{e(a)}$。取第 $i$ 个坐标，得 $\sum_a c_a s_{i,f_{e(a)}}$，其中列下标为框架向量对应的基指标。该坐标的模至多向量范数，再用算子范数得到上界 $\|sy\|\|w\|$。 [Lean 源码 · 把标量和识别为矩阵作用的一项](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=31#L28)

### L33 besselSize_le

Bessel 大小记为 $B(y)=\inf_{s\in\mathcal S}(\|sy\|+1)$。各项有共同下界 $1$，所以任取 $s\in\mathcal S$ 都给出上界 $B(y)\le\|sy\|+1$。 [Lean 源码 · 用下确界不大于任一项](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=34#L33)

### L38 exists_norm_le_of_besselSize_le

若 $B(y)\le T$，则有 $s\in\mathcal S$ 使 $\|sy\|+1<T+1$，因为 $B(y)<T+1$。分解 $s^{-1}=u^{-1}h$，其中 $u\in\mathcal U$、$h\in\mathcal H$，故 $u=hs$。$\mathcal H$ 的矩阵在 Euclidean 范数下酉，左乘它不改算子范数，所以 $\|uy\|=\|sy\|<T$。 [Lean 源码 · 逼近下确界再去掉正定酉因子](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=42#L36)

### L44 besselSize_besselS_mul

若 $s\in\mathcal S$，则 $u\mapsto us$ 是 $\mathcal S$ 的双射。将 $B(sy)$ 的下确界沿此双射重编，即得 $B(sy)=B(y)$。 [Lean 源码 · 对 Bessel 子群的右乘重编指标](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=45#L44)

### L47 besselSize_le_norm_mul

对任意 $s\in\mathcal S$，由 $sy'=sx(x^{-1}y')$ 和 $\|x^{-1}y'\|\ge1$，

$$
B(y')\le\|sy'\|+1\le\|x^{-1}y'\|(\|sx\|+1).
$$

对所有 $s$ 取下确界，得 $B(y')\le\|x^{-1}y'\|B(x)$。 [Lean 源码 · 次乘性与下确界](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=50#L47)

### L52 continuous_besselSize

上一个不等式交换 $x,y'$ 后还给出 $B(x)/\|y'^{-1}x\|\le B(y')$。当 $y'\to x$，两个矩阵因子的算子范数都趋于 $\|I\|=1$，上下界趋于 $B(x)$，所以 $B$ 连续。 [Lean 源码 · 用相反方向的两个界夹逼](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=55#L52)

### L57 norm_inclMatrix_le_one

单射 $e$ 对应的列包含矩阵将坐标向量嵌入不同位置，其余坐标补零。它保持 Euclidean 范数，因此算子范数至多一。空定义域时算子为零。 [Lean 源码 · 由包含矩阵各列正交归一得算子范数界](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=59#L57)

### L61 norm_J₁

$J$ 是 Hermitian 且 $J^2=I$，所以它是 Euclidean 酉矩阵，算子范数为一。 [Lean 源码 · Hermitian 对合是酉矩阵](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=61#L61)

### L64 norm_le_of_mem_frameBox

设 $M\ge1$，且 $A=x^{-1}$ 把每个 $e_a,e_a^\vee,z$ 送到长度至多 $M$ 的向量，其中 $e_a^\vee$ 表示双曲对偶基向量。由酉性 $AJA^*=J$，所以

$$
AA^*=J+A(I-J)A^*,\qquad
I-J=\sum_{a<o}(e_a-e_a^\vee)(e_a-e_a^\vee)^*+2zz^* .
$$

中间正定块在 $I-J$ 中没有贡献。秩一矩阵 $vv^*$ 的算子范数为 $\|v\|^2$，且 $\|A(e_a-e_a^\vee)\|\le2M$、$\|Az\|\le M$。由三角不等式，$\|A\|^2=\|AA^*\|\le 1+(4o+2)M^2$。结合 $\|x\|=\|A\|$、$M\ge1$，可得 $\|x\|+1\le 8(o+1)M$。 [Lean 源码 · 只用框架及其双曲对偶列界住整个矩阵](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=75#L63)

### L77 norm_inner_J₁_le

由 Cauchy–Schwarz 和 $\|J\|=1$，有 $|\langle v,Jw\rangle|\le\|v\|\|w\|$。 [Lean 源码 · Hermitian 配对的 Euclidean 范数界](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=78#L77)

### L80 realFrameGram_eq_inner

$Z(x)_{ab}=f_a^*Jx f_b$。因为 $y'^{-1}$ 保持 $J$，同时移动该式的两个向量，得到

$$
Z(x)_{ab}=\langle F_a(y'),J F_b(x^{-1}y')\rangle.
$$

[Lean 源码 · 同时将两向量左移到任意基点](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=82#L80)

### L84 realFrameGram_mul_invariant

若 $s$ 属于 $\mathcal U_0$ 与 $\mathcal H$ 生成的子群，则 $sF=F$。右乘时 $Z(xs)=F^*Jx(sF)=Z(x)$。左乘时 $F^*Js=(s^{-1}F)^*J=F^*J$，所以 $Z(sx)=Z(x)$。 [Lean 源码 · 左右作用都保持框架配对](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=86#L84)

### L88 realFrameGram_eq_frameMatrix_mul

对 $s\in\mathcal U$，有 $sF=FM(s)$。因此

$$
M(s)^*Z(sx)=(sF)^*J(sx)F=F^*JxF=Z(x).
$$

[Lean 源码 · 通过框架矩阵吸收左乘幺幂元](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=90#L88)

### L92 norm_realFrameGram_le_mul

将 $Z(x)_{ab}$ 写成两个移动框架向量的 $J$ 配对，代入配对范数界，得到

$$
|Z(x)_{ab}|\le\|F_a(y')\|\,\|F_b(x^{-1}y')\|.
$$

[Lean 源码 · 结合配对公式与 Cauchy–Schwarz](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=93#L92)

### L97 besselSize_le_of_dual

设 $M\ge1$，$V_0,\ldots,V_{2o}$ 的长度至多 $M$，前 $o+1$ 个是 $x^{-1}F$ 的列。假设对于 $a+b\le2o$，配对 $\langle V_a,JV_b\rangle$ 在 $a+b=2o$ 时为 $-1$、在 $a+b<2o$ 时为零。对前 $o+1$ 个线性无关的列作 Euclidean Gram–Schmidt，得到正交列 $g_a$。原列 $V_b$ 等于 $g_b$ 加上较早的 $g_a$ 的线性组合，所以过渡矩阵上三角且对角为一。将过渡矩阵提升为 $\mathcal U$ 的元 $u$。按框架变换公式和上三角系数逐列求出 $(ux)^{-1}f_a=g_a$。 [引用引理 · 上三角幺幂矩阵的酉提升](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean#l208-framematrix_liftunitri "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 用幺幂元实现框架的 Gram–Schmidt](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=106#L97)

正交投影给出 $\|g_a\|\le\|V_a\|\le M$。因 $g_a$ 由 $V_a$ 减去较早列的组合，配对假设给出 $\langle g_a,JV_{2o-a}\rangle=-1$。于是 $1\le \|g_a\|M$。令 $v_a=g_a/\|g_a\|^2$，则 $\|v_a\|\le M$。对 $a<o$，取 $B_a=Jv_a$。这些列满足 $\langle g_b,JB_a\rangle=\delta_{ba}$，并彼此 $J$ 正交，因为 $g_0,\ldots,g_{o-1}$ 张成的子空间各向同性。 [Lean 源码 · 配对条件给出正交列的下界和短对偶列](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=118#L107)

对 $s=(ux)^{-1}$，将标准双曲对偶列改成 $B_a$ 的引理给出某个 $u_0\in\mathcal U_0$，使 $(su_0)e_a^*=B_a$。此右乘保持 $sF$，所以 $(su_0)$ 的框架列及其双曲对偶列都长至多 $M$。由框架盒的算子范数界，$\|u_0^{-1}ux\|+1\le8(o+1)M$。$u_0^{-1}u\in\mathcal S$，故 $B(x)$ 也至多该值。 [引用引理 · 用固定框架的幺幂元指定对偶列](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean#l217-exists_mul_unipotentof_dualcols_eq) · [Lean 源码 · 应用列长控制并取 Bessel 大小的上界](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=127#L116)

[Lean 源码](/?file=src%2FNew%2FRealPlace%2FFrameNorm.lean&view=source&end=127#L97)
