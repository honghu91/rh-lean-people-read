# 实位框架与 Bessel 幺幂群的矩阵坐标

设 $o=\varrho$、$n=o+1$。用 $X,W,z,D$ 分别表示各向同性列、正定列、负末列和双曲对偶列。框架为 $F=(X,z)$。下文先计算复矩阵的 Gauss 坐标体积，再构造固定框架的幺幂元和上三角框架矩阵的提升。 [框架、对偶列和幺幂参数](#l22-shapeg%E2%82%81 "从这组定义或引理的第一条中文小节开始")

### L22 Shape.G₁

取分裂参数为一的 Hermitian 空间，其中有 $o$ 个双曲平面、正定空间 $X_0$ 与负单位列 $z$。保持该形式的复矩阵组成实位群 $G_1$。 [Lean 源码 · 实位群为标准形式的酉群](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=22#L20)

### L25 Shape.FrameMat

框架有 $n=o+1$ 列，故两套框架之间的配对矩阵属于 $M_n(\mathbb C)$。 [Lean 源码 · 框架矩阵的指标](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=25#L24)

### L29 Shape.J₁

记 $J_1$ 为该形式在标准基下的 Gram 矩阵。每个 $e_a$ 与 $e_a^*$ 的配对为一，$X_0$ 的块为单位阵，$z$ 的自配对为负一。 [Lean 源码 · 实位标准形式的 Gram 矩阵](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=29#L27)

### L32 Shape.frameCols

将 $e_1,\ldots,e_o,z$ 按这个顺序排列为列矩阵，即得 $F$。 [Lean 源码 · 用坐标包含矩阵选取框架列](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=32#L31)

### L36 Shape.dualFrameCols

另取 $e_1^*,\ldots,e_o^*$，再添上 $X_0$ 中由 $k_0$ 指定的单位列，形成与框架列数相同的补充列组。 [Lean 源码 · 双曲对偶列加指定正定列](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=36#L34)

### L40 Shape.isotropicCols

矩阵 $X$ 只包含第一个双曲块的标准列 $e_1,\ldots,e_o$。这些列张成各向同性空间。 [Lean 源码 · 取双曲块的第一组列](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=40#L38)

### L43 Shape.definiteCols

矩阵 $W$ 由 $X_0$ 的标准基列组成，列指标为 $\kappa$。 [Lean 源码 · 选出正定中间块的各列](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=43#L42)

### L47 Shape.dualCols

矩阵 $D$ 由最后一块的列 $e_1^*,\ldots,e_o^*$ 组成，与 $X$ 双曲配对。 [Lean 源码 · 选出另一组双曲列](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=47#L45)

### L50 Shape.zCol

这一单列矩阵的列是负单位向量 $z$。 [Lean 源码 · 选择标准框架末列](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=50#L49)

### L54 Shape.UnipotentParams

固定框架的幺幂元用两个矩阵参数表示。第一个为 $A\in M_{o,|\kappa|}(\mathbb C)$，第二个为 $B\in M_o(\mathbb R)$，后者用来表示斜 Hermitian 块。 [Lean 源码 · 幺幂矩阵的复参数与实参数](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=54#L52)

### L60 frameVector

对于群元素 $y$，移动框架的第 $a$ 列为 $y^{-1}f_a$。将它视作标准 Euclidean 空间中的向量。 [Lean 源码 · 从 $y^{-1}$ 取对应框架列](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=60#L58)

### L64 realFrameGram

记 $Z(y)_{ab}=h(f_a,yf_b)$，其中 $h(v,w)=v^*J_1w$。这是固定框架和其 $y$ 平移之间的矩阵。 [Lean 源码 · 取两套框架间的 Gram 配对](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=64#L62)

### L68 freeEntries

对给定的位置条件 $p$，从矩阵中抽取满足 $p$ 的第一块行上的复数项，并取每个 $(e_a,e_a^*)$ 项的虚部。矩阵取坐标和取虚部都是连续实线性操作。 [Lean 源码 · 抽取自由复项及对角位置的虚部](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=72#L66)

### L76 IsFreeEntry₀

固定框架时，在第 $a$ 个各向同性行，所选复项包括正定列上的所有项及对偶列 $e_b^*$ 中 $b>a$ 的项。 [Lean 源码 · 固定框架的矩阵位置条件](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=76#L74)

### L80 IsFreeEntry

一般幺幂元允许上述行的各向同性列和对偶列在 $b>a$ 时提供自由项，中间块每列都提供自由项。 [Lean 源码 · 按列所在块给出自由位置](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=81#L78)

### L87 actOnCols

对列矩阵 $C$ 定义 $I-CC^*+ChC^*$。若 $C^*C=I$，则 $CC^*$ 是到列空间的正交投影。代入 $Cv$ 得 $Chv$，代入满足 $C^*v=0$ 的向量得 $v$，故这个矩阵在列空间按 $h$ 作用，补空间上为恒等。 [Lean 源码 · 列空间上的作用矩阵公式](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=88#L85)

### L92 UpperEntries

只对指标对 $(a,b)$ 满足 $a<b$ 的地方给出一个复数，得到上三角幺幂矩阵的自由坐标族。 [Lean 源码 · 严格上三角指标集](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=92#L90)

### L96 unitriMatrix

把给定坐标放到严格上三角项，主对角线上放一，下三角放零。 [Lean 源码 · 由自由项组装上三角幺幂矩阵](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=97#L94)

### L99 continuous_unitriMatrix

组装所得每个矩阵项都是输入坐标的投影或常数。有限乘积中逐坐标连续给出整矩阵连续。 [Lean 源码 · 展开矩阵各项后验证连续性](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=100#L99)

### L102 isHermInvolution_J₁

$J_1$ 将两组双曲列互换，在 $X_0$ 上为恒等，在 $z$ 上乘负一。它等于自身的共轭转置，且作用两次为恒等，故为 Hermitian 对合。 [Lean 源码 · 逐块验证自伴性与对合性](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=103#L102)

### L105 实位 Gram 矩阵是 Hermitian 单位

上一条已给出自伴性，且 $J_1^2=I$ 使 $J_1$ 可逆，故满足 Hermitian 且为单位的条件。 [Lean 源码 · 从 Hermitian 对合取得 Hermitian 单位实例](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source#L105)

### L116 lintegral_bruhat_coords

对 $n$ 阶复矩阵取 Gauss 坐标 $Z=L\operatorname{diag}(c)U$，其中 $L$ 下三角幺幂、$U$ 上三角幺幂。在第一个对角坐标 $c_0\ne0$ 时，写 $\ell,u$ 为 $L,U$ 的首列、首行去掉对角项后的部分，$Z'$ 为余下 $n-1$ 阶的 Gauss 乘积。则

$$
Z=
\begin{pmatrix}
c_0&c_0u\\
c_0\ell&Z'+c_0\ell u
\end{pmatrix}.
$$

固定 $c_0$ 后，余块只作平移，首行与首列各有 $n-1$ 个复坐标乘以 $c_0$，所以实 Jacobian 因子为 $|c_0|^{4(n-1)}$。用上三角幺幂矩阵的共轭转置表示 $L$ 时，坐标共轭保持 Lebesgue 测度。矩阵空间中首项满足 $c_0=0$ 的超平面零测。对余块归纳，并对任意非负可测函数使用 Tonelli 定理，得到总因子 $\prod_{a=0}^{n-1}|c_a|^{4(n-1-a)}$，零阶时为空积。 [Lean 源码 · 对首行首列缩放、余块平移并按矩阵阶归纳](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=138#L113)

### L149 conjTranspose_inclMatrix_mul

坐标包含矩阵的各列是对应的标准基向量。用其共轭转置从左乘 $M$，就是按 $e$ 指定的指标取 $M$ 的各行，列指标保持。 [Lean 源码 · 将左乘坐标包含的转置识别为取行](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=150#L149)

### L152 inclMatrix_gram_eq_zero

若两个坐标集互不相交，则两套标准列两两正交，所以两组列的混合 Gram 矩阵为零。 [Lean 源码 · 不同标准基列的配对为零](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=153#L152)

### L155 inclMatrix_gram_eq_one

若指标映射单射，选出的标准列不同且正交归一，故它们的 Gram 矩阵为单位阵。 [Lean 源码 · 单射的坐标包含给出正交归一列](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=156#L155)

### L160 mul_mul_eq_of_mul_eq

若 $AB=C$，则用矩阵乘法结合律得 $A(BM)=(AB)M=CM$。 [Lean 源码 · 重排括号并代入矩阵等式](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source#L160)

### L162 inclMatrix_gram_mul_eq_zero

两个坐标集互不相交时，右括号内的矩阵乘积可先计算两套标准列的混合 Gram 矩阵。由 L152 此矩阵为零，右乘 $M$ 仍为零。 [Lean 源码 · 混合 Gram 为零后再右乘](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=163#L162)

### L165 inclMatrix_gram_mul_eq_self

指标映射单射时，先算坐标列的 Gram 矩阵得单位阵，再右乘 $M$ 即得 $M$。 [Lean 源码 · 正交归一列的 Gram 矩阵保持 $M$](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=166#L165)

### L168 J₁_eq

在标准列分解下，

$$
J_1=XD^*+DX^*+WW^*-zz^*.
$$

前两项给两组双曲列的配对，后两项分别给正定与负定块。 [Lean 源码 · 用四个列矩阵写出 Gram 分解](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=169#L168)

### L176 unipotentOf

取参数 $(A,B)$，写 $C=S(B)-AA^*/2$，其中 $S(B)$ 斜 Hermitian。所构造的矩阵固定 $X,z$，把 $W,D$ 送到 $W+XA$ 与 $D-WA^*+XC$。新 $W$ 的 Gram 仍为单位阵，新 $W,D$ 之间的配对为 $-A^*+A^*=0$。新 $D$ 的 Gram 为 $C+C^*+AA^*=0$，与 $X$ 的配对仍为单位阵。因此所有块的配对都保持，这给出 $U(A,B)\in G_1$。 [Lean 源码 · 组装固定框架的矩阵并检查保持 $J_1$](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=178#L174)

### L182 embedH

将 $h\in U(\kappa)$ 在正定块 $X_0$ 内按 $h$ 作用，其他标准列保持。这个分块作用保持原来的 Hermitian 形式。 [Lean 源码 · 将紧酉群嵌入中间正定块](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=182#L180)

### L184 norm_embedH_mul

嵌入的矩阵在标准 Euclidean 内积下也是酉矩阵，因为它在正定块上酉，在其 Euclidean 正交补上恒等。因此左乘它保持算子范数。 [Lean 源码 · 左乘 Euclidean 酉矩阵的范数等式](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=185#L184)

### L189 liftUnitri

设框架上的上三角幺幂矩阵写为 $\begin{pmatrix}a&v\\0&1\end{pmatrix}$。提升固定 $W$，把 $X,z,D$ 分别送到

$$
Xa,\qquad z+Xv,\qquad
\bigl(D+zv^*+\tfrac12Xvv^*\bigr)a^{-*},
$$

其中 $a^{-*}=(a^{-1})^*$。因 $a$ 上三角幺幂，$\det a=1$，源码使用的伴随矩阵等于 $a^{-1}$。新 $X,D$ 的配对为 $a^*a^{-*}=I$。新 $z,D$ 的配对中，$-v^*$ 与 $v^*$ 抵消。新 $D$ 的 Gram 中，两份 $\tfrac12 vv^*$ 与来自负列的 $-vv^*$ 抵消，故仍各向同性。新 $z$ 仍有自配对 $-1$。其余配对由列分解直接保持，因此这个提升属于 $G_1$。 [Lean 源码 · 补上双曲对偶列以保持 Hermitian 形式](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=195#L187)

### L202 coe_embedH

$WW^*$ 是正定块的 Euclidean 正交投影。由 $I-WW^*+WhW^*$ 在该块按 $h$ 作用、其余保持，可知它就是嵌入的矩阵。 [Lean 源码 · 用列投影改写紧子群嵌入的矩阵](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source#L202)

### L204 unipotentOf_mem_besselU0

$U(A,B)$ 的新项只从较高层的列送到较低层的行，故按层级是上三角幺幂矩阵。同时它固定框架 $X,z$，所以属于固定框架的子群 $\mathcal U^0$。 [固定框架的子群条件](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean#l159-framematrix_unitriangular "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 逐项验证 $U(A,B)$ 属于该子群](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source#L204)

### L208 frameMatrix_liftUnitri

提升在 $X$ 上乘 $a$，把 $z$ 写成 $z+Xv$。所以取框架行与列得到上三角矩阵 $\begin{pmatrix}a&v\\0&1\end{pmatrix}$，正是原来的框架矩阵。 [Lean 源码 · 取提升的框架子矩阵](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=208#L206)

### L212 liftUnitri_mem_besselU

在前面的各向同性层上，$a$ 是上三角幺幂矩阵。对偶块 $a^{-*}$ 按通常指标为下三角幺幂。由于对偶层的指标次序反向，它在层级上也是上三角幺幂。其余非对角块从 $z$ 到前部，或从对偶块到较低层，也只出现在允许位置。因此提升属于 $\mathcal U$。 [用层级的上三角条件刻画 $\mathcal U$](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FColumnLattices.lean#l70-mem_besselu) · [Lean 源码 · 检查提升的各块符合层级](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=213#L210)

### L217 exists_mul_unipotentOf_dualCols_eq

设目标列组 $B_0$ 各向同性，且与 $sF$ 双曲配对，其中与 $sz$ 的配对为零。将目标左乘 $s^{-1}$，即可在标准框架中工作。配对条件固定对偶块为单位阵，并令 $z$ 分量为零，所以可写成 $D+WR+XT$。各向同性给出

$$
T+T^*+R^*R=0.
$$

取 $A=-R^*$，并选实坐标 $B$ 使 $S(B)=(T-T^*)/2$。于是 $T=S(B)-AA^*/2$，所以标准框架下的目标正是 $U(A,B)D$。再左乘 $s$ 得到所需的列组。 [Lean 源码 · 先搬回标准框架，再从各块读出幺幂参数](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=221#L215)

### L223 exists_embedH_eq_of_fix_frameCols

若 $sF=F$，标准对偶列 $D$ 与 $sF$ 具有所需配对。应用上一条取 $U(A,B)$，使 $sU(A,B)$ 固定 $D$。这个乘积也固定 $X,z$。保持 $J_1$ 使它保留这些列所张空间的正交补 $X_0$，并在那里按一个紧酉元 $h$ 作用。因此 $sU(A,B)=\iota(h)$。 [Lean 源码 · 补到固定全部双曲列，再识别剩余紧块](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=226#L223)

### L228 mem_besselU0_iff_unipotentOf

任一 $U(A,B)$ 已知属于 $\mathcal U^0$。反向设 $u\in\mathcal U^0$，则 $u^{-1}$ 也固定框架。上一条给出 $u^{-1}U(A,B)=\iota(h)$。左侧属于 $\mathcal U$，在中间层的矩阵块必须是单位阵。因此 $h=1$，从而 $u=U(A,B)$。 [Lean 源码 · 用紧块和幺幂群的交平凡得到参数化](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=231#L228)

### L235 Shape.besselHaar₀

在复参数与实参数的直积上取 Lebesgue 测度，经 $(A,B)\mapsto U(A,B)$ 推前到 $\mathcal U^0$。 [Lean 源码 · 固定框架幺幂群的坐标测度](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=235#L233)

### L239 Shape.besselHaar

对框架上三角坐标 $x$ 取 Lebesgue 测度，对 $u_0\in\mathcal U^0$ 取上述推前测度。将乘积沿 $(x,u_0)\mapsto u_0\widetilde x$ 再次推前，得到 $\mathcal U$ 上的测度。 [Lean 源码 · 乘以框架提升后的坐标测度](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=240#L237)

### L244 besselQuotMeasure

用 $\mathcal U$ 的选定测度构造轨道积分的截断函数。以该截断给 $G_1$ 的 Haar 测度加权，就得到在左 $\mathcal U$ 不变函数上计算 $\mathcal U\backslash G_1$ 积分的测度。 [数学证明 · 截断与轨道展开](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l75-measurepreserving_orbitmeasure) · [Lean 源码 · 实位幺幂轨道测度](/?file=src%2FLib%2FDiscreteSeries%2FBessel%2FUnipotentCoords.lean&view=source&end=244#L242)
