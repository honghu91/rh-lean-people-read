# 射影空间的标准图与相等点的方程

### L20 projSpace

对 $k$-代数 $A$，取坐标生成单位理想的向量，按 $A^\times$ 的标量作用取商。代数映射 $\phi:A\to B$ 逐坐标作用。生成 $1$ 的线性组合映到 $1$，所以像仍可取作代表。若 $w=uv$ 且 $u$ 是单位，则 $\phi(w)=\phi(u)\phi(v)$ 且 $\phi(u)$ 是单位，故映射可下降到商。在代表向量上逐坐标验证恒等及复合法则。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FLocusEquations.lean&view=source&end=22#L20)

### L26 projSpace.exists_isUnit_of_span_eq_top

若每个 $v_i$ 都不是单位，则在局部环 $A$ 的极大理想中。它们生成的理想也落在这个真理想中，与生成单位理想矛盾。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FLocusEquations.lean&view=source&end=27#L26)

### L31 projSpace.mk

将向量 $v$ 与其坐标生成单位理想的证据 $h$ 一起作为代表，取它的单位标量轨道。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FLocusEquations.lean&view=source&end=32#L31)

### L34 projSpace.mk_eq_mk_iff_exists_unit

由轨道商的等价关系，两个代表相等恰在有单位缩放将其中一个送到另一个时。使用逆单位即可选定方向为 $uv=w$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FLocusEquations.lean&view=source&end=35#L34)

### L37 projSpace.mk_eq_mk_iff_cross_mul

若 $w=uv$，交换乘法给 $v_a w_b=w_a v_b$。反之，设所有这些等式成立。由 $v$ 的坐标生成单位理想，选 $a_i$ 使 $\sum_i a_i v_i=1$。把 $v_iw_j=w_iv_j$ 乘 $a_i$ 后对 $i$ 求和，得 $w_j=cv_j$，其中 $c=\sum_i a_iw_i$。所有 $w_j$ 属于 $(c)$，且它们也生成单位理想，故 $c$ 是单位。由 L34 得两代表的类相等。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FLocusEquations.lean&view=source&end=41#L37)

### L45 projSpace.affinePoint

在 $v$ 的第 $i$ 个位置插入 $1$，其他位置按原序使用 $v$。新向量有一个单位坐标，故由 `span_eq_top_of_isUnit` 可取它的射影类。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FLocusEquations.lean&view=source&end=46#L45)

### L48 projSpace.mk_mem_stdChart_iff

标准图的任一点由多项式环的一个取值映射给出，其代表向量第 $i$ 项为 $1$。若与 $[v]$ 相等，L34 给出单位缩放，因此 $v_i$ 是单位。反之，若 $v_i=u\in A^\times$，用 $u^{-1}v$ 的其余坐标作为多项式变量的取值。插入的第 $i$ 项就是 $(u^{-1}v)_i=1$，所以由该取值映射得到的点等于 $[v]$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FLocusEquations.lean&view=source&end=51#L48)

### L55 projSpace.exists_eq_single_of_mul_eq_zero

设 $k$ 是特征零的域，$A$ 为局部 $k$ 代数。设 $v,w$ 的坐标各生成单位理想，且对每个 $i$ 都有 $(w_1-iw_0)v_i=0$。由 L26 取单位坐标 $v_j$。在该等式取 $i=j$ 并消去 $v_j$，得 $w_1=jw_0$。$w$ 的坐标生成单位理想，故 $w_0$ 为单位。原等式消去这个单位后给 $(j-i)v_i=0$。若 $v_i\ne0$，域 $k$ 的非零标量作用可逆，故 $j-i$ 在 $k$ 中等于零。由特征零，$i=j$。于是 $\sum_i v_i=v_j$，$w_0\sum_i v_i$ 为单位。向量 $v$ 和 $w$ 分别是仅第 $j$ 项为 $1$ 的向量和 $(1,j)$ 的单位倍，给出所求的射影点对。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FLocusEquations.lean&view=source&end=64#L55)

### L70 projSpace.stdChart

取 $d$ 个变量的多项式环，用第 $i$ 坐标为 $1$、其他坐标为变量的点作图。坐标环上用于验证 étale 条件的映射是恒等。两组变量取值映为同一点时，以第 $i$ 坐标和每个其他坐标应用 L37，得两组取值逐项相同。对任意代表 $v$，L48 给出图像的逆像是 $v_i$ 成为单位的位置，由主理想 $(v_i)$ 给出这个单位开集。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FLocusEquations.lean&view=source&end=73#L70)

### L75 projSpace.hasAtlas

对域值点，由 L26 有一个非零即为单位的坐标，由 L48 落在相应标准图中。这些图由有限集 $\mathrm{Fin}(d+1)$ 编号。对任意代数上的两点取代表 $v,w$，用所有 $v_aw_b-w_av_b$ 生成一个理想。进一步取值时，杀掉该理想恰等价于这些差全部为零，也就由 L37 判定两点相同。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FLocusEquations.lean&view=source&end=79#L75)

### L83 projSpace.lineProductMap

对代表 $v,w$，取首坐标 $w_0\sum_i v_i$，其余坐标为 $(w_1-iw_0)v_i$。由域值判据，证明这些坐标生成 $A$ 的单位理想，只须核对任意到域的取值后不会全部为零。在域中若其余坐标全为零，L55 保证首坐标为单位。以单位缩放任一个代表时，新向量整体乘相应单位，故射影类不变。有限和、乘法及来自 $k$ 的标量均与代数映射相容，故构造自然。 [借助域值检验单位理想](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FOpenSubfunctors.lean#l100-map_eq_top_iff_fields) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FLocusEquations.lean&view=source&end=89#L83)

### L93 eq_comp_structureMap_of_ker_le

对 $r\in R$，元素 $r-\zeta(r)1$ 在 $\ker\zeta$ 中，故也在 $\ker\phi$ 中。由 $\phi$ 保持标量，得 $\phi(r)$ 是 $\zeta(r)$ 的结构像。对所有 $r$ 比较即得结论。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FLocusEquations.lean&view=source&end=94#L93)

### L98 CutsOutLocus

对任意 $k$-代数 $C$ 及 $\alpha:R\to C$，要求以下条件等价。其一，$\alpha$ 杀掉所有 $f_i$ 生成的理想。其二，$x$ 在 $\alpha$ 下的像满足 $P$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FLocusEquations.lean&view=source&end=99#L98)

### L101 mem_offPoints_iff

若 $x\in\mathrm{offPoints}(s)(K)$，以恒等 $K\to K$ 检验即知 $x$ 不来自 $s$。反之，若没有 $z\in s$ 使 $x$ 等于 $z$ 的结构像，则 $x$ 与每个这样的像是域 $K$ 上的一对不同点。由可分性及 `mem_offDiagonal_of_ne`，它们在任何域取值后仍不同。结构映射与取值复合相容，因而任意域取值后的 $x$ 都不来自 $s$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FLocusEquations.lean&view=source&end=103#L101)

### L105 CutsOutLocus.preimage_fieldLocus_not

取测试点 $\alpha:R\to A$，记 $I=(g_i)_i$。左边要求沿任意 $\psi:A\to K$ 到域后，$\psi\alpha(x)$ 不满足 $P$。由切出方程的性质，这等价于不存在这样的 $\psi$ 杀掉 $I$ 在 $A$ 中的像。依 `map_eq_top_iff_fields`，这恰等价于 $\alpha(g_i)$ 生成 $A$ 的单位理想，即右边。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FLocusEquations.lean&view=source&end=107#L105)
