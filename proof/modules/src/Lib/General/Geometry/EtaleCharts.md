# Étale 图的提升、缩小、乘积和图册

### L17 类型类实例 L17

对两个乘积点，分别取判定两个分量相等的理想 $I_X,I_Y$。乘积点相等当且仅当两个分量相等，等价于测试同态的核同时包含 $I_X,I_Y$，也就是包含 $I_X+I_Y$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FEtaleCharts.lean&view=source&end=18#L17)

### L21 CommAlg.toAway

取局部化结构映射 $A\to A[1/g]$，由标量塔将它视作 $k$-代数箭头。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FEtaleCharts.lean&view=source#L21)

### L23 CommAlg.exists_toAway_comp_iff

若 $\phi$ 经 $A[1/g]$ 分解，则 $\phi(g)$ 是已倒置的 $g$ 的像，故为单位。反之，$\phi(g)$ 为单位时，由 liftAlgHom 的局部化泛性质构造分解。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FEtaleCharts.lean&view=source&end=24#L23)

### L26 EtaleChart.point_mem_locus

用恒等箭头作 a.point 属于图像的见证，函子把恒等映为恒等。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FEtaleCharts.lean&view=source#L26)

### L30 EtaleChart.isOpenSub_of_le_locus

先证 $V$ 由其域值点判定。若一点沿所有到域的映射均落入 $V$，则都落入图像，故由 $a$ 的图像开性该点本身在图像内。对图像内该点用拉回的开性，又推出该点在 $V$。反向由自然性。

固定测试点 $x\in X(A)$。取由所有满足以下条件的 $g\in A$ 生成的理想：对任何把 $g$ 送到单位的 $A\to B$，$x$ 的像落入 $V$。沿 $A\to K$ 的域值点若有某个这样的 $g$ 非零，则它属于 $V$。反过来，若域值点属于 $V$，先用图像开性取 $f$，使 $f$ 在 $K$ 中非零且 $x$ 在 $A[1/f]$ 上落入图像。到 $K$ 的箭头分解过此局部化。用拉回的开性，在 $A[1/f]$ 中取 $h$，使其在 $K$ 中非零且倒置它后点落入 $V$。写 $h=r/f^n$，取 $g=fr$。则 $g$ 在 $K$ 中非零，且倒置 $g$ 会同时倒置 $f$ 与 $h$。由此所取理想给出域值点的开集，再用 isOpenSub_fieldLocus。 [开子函子中的基本开邻域](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FOpenSubfunctors.lean#l107-isopensubexists_basicopen) · [由域值点判定开子函子](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FOpenSubfunctors.lean#l111-isopensub_fieldlocus) · [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FEtaleCharts.lean&view=source&end=37#L30)

### L40 polyEval

用多变量多项式求值，将 $X_i$ 送到给定的 $x_i$，取其底层环同态。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FEtaleCharts.lean&view=source#L40)

### L44 EtaleChart.polyAlgebra

将 $\mathrm{polyEval}(a.\mathrm{coordinate})$ 变成环 $a.R$ 上的多项式环代数结构。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FEtaleCharts.lean&view=source#L44)

### L48 类型类实例 L48

多项式环在 $k$ 上光滑，图的环沿坐标映射在多项式环上 étale，因而光滑。由 Smooth.comp 得图的环在 $k$ 上光滑。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FEtaleCharts.lean&view=source#L48)

### L55 etale_polyEval_iff

设底环 Noether，且图环在其上有限型。令 $P=k[X_i]$。若 $P\to R$ étale，给定方零满射 $\pi:B\to A$、箭头 $\zeta:R\to A$ 及坐标提升 $b_i$，用 $X_i\mapsto b_i$ 给 $B$ 赋予 $P$-代数结构，$A$ 取其约化结构。此时 $\zeta$ 是 $P$-线性的代数映射。由形式光滑性存在提升，形式非分歧性给唯一性。保持 $P$ 的结构恰好说提升取指定坐标值。

反过来，对任一 $P$-代数 $B$ 和方零理想 $J$，取 $b_i$ 为 $X_i$ 在 $B$ 的像，使用假设提升任意 $P$-代数映射 $R\to B/J$。因提升保持指定坐标，仍为 $P$-代数映射，且唯一。因此形式 étale。$R$ 在 $k$ 上有限型，故亦在 $P$ 上有限型。$P$ 为有限变量的 Noether 环，故有限型提升为有限表示，得 étale。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FEtaleCharts.lean&view=source&end=70#L55)

### L72 EtaleChart.lift_unique

用 etale_polyEval_iff，固定两箭头共有的约化映射及坐标值，两者都是同一个提升问题的解，故相等。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FEtaleCharts.lean&view=source&end=74#L72)

### L78 EtaleChart.restrict

对方零满射及 $R$ 上的待提升箭头 $\zeta$，先把 $\zeta$ 与 $\phi:a.R\to R$ 复合，用 $a$ 的 étale 提升条件，将这个复合连同指定坐标提升到方零扩张上。该提升给出 $X$ 中的点，其约化落入 $R$ 所代表的开图像。开性在方零扩张上给出该点也落入此图像，因而来自某个 $R$ 的箭头。由 $a$ 的图点映射单射，此箭头与 $\phi$ 的复合就是先前所得提升，故坐标正确。由 $R$ 的图点映射单射，该箭头的约化为 $\zeta$。对任一另一提升，先用 $a$ 的提升唯一性取得相同复合，再用 $R$ 图点映射的单射性。由 etale_polyEval_iff 得新坐标 étale，给定的单射性与开性组成图。 [平方零扩张上保持开子函子成员资格](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FOpenSubfunctors.lean#l115-isopensubmem_of_issquarezero) · [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FEtaleCharts.lean&view=source&end=84#L78)

### L88 EtaleChart.away

用 $a.\mathrm{restrict}$ 沿 $a.R\to a.R[1/g]$ 传递点与坐标。两个局部化箭头给同一点时，$a$ 的图点映射单射给出它们在 $a.R$ 上相同，故由局部化泛性质相等。图像在 $a$ 的图内恰由 $g$ 取单位切出，是主开集。用 isOpenSub_of_le_locus 得它在 $X$ 中开。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FEtaleCharts.lean&view=source&end=91#L88)

### L93 EtaleChart.mem_locus_away

点 $X(\phi)(a.\mathrm{point})$ 属于局部化图像，当且仅当 $\phi$ 通过 $a.R[1/g]$ 分解，因 $a$ 的图点映射单射。再用 CommAlg.exists_toAway_comp_iff。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FEtaleCharts.lean&view=source&end=94#L93)

### L98 IsOpenSub.exists_chart_le

先由覆盖性取含域值点 $x$ 的图，并表示 $x$ 为其泛点沿 $\phi$ 的像。由 $U$ 开取基本开条件 $f$，使 $\phi(f)\ne0$，且倒置 $f$ 时泛点进入 $U$。域中 $\phi(f)$ 为单位，故 $x$ 仍在 $a.\mathrm{away}(f)$ 中。该图的泛点属于 $U$，因为局部化使 $f$ 成为单位。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FEtaleCharts.lean&view=source&end=101#L98)

### L105 tensorInl

取 includeLeft，送 $a$ 到 $a\otimes1$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FEtaleCharts.lean&view=source#L105)

### L109 tensorInr

取 includeRight，送 $b$ 到 $1\otimes b$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FEtaleCharts.lean&view=source#L109)

### L112 existsUnique_tensor_desc

用 productMap 构造 $\chi(a\otimes b)=\phi(a)\psi(b)$。它与两因子规范映射的复合分别为 $\phi,\psi$。任一符合这两个等式的代数映射在每个纯张量上有同样值，故唯一。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FEtaleCharts.lean&view=source&end=113#L112)

### L116 range_pointMap_prod

沿张量环的箭头映出的两个泛点分别属于两图，所以像包含于右侧。反之，若两个分量分别由图环的箭头给出，由 existsUnique_tensor_desc 合成张量环的箭头，实现该点对。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FEtaleCharts.lean&view=source&end=119#L116)

### L123 EtaleChart.prod

取图环的张量积，取两泛点经规范映射的点对，坐标为 $(x_i\otimes1,1\otimes y_j)$。对方零满射与提升问题，分别在两环上用 etale_polyEval_iff 作唯一的指定坐标提升，再用 existsUnique_tensor_desc 组合，得到所需张量环箭头。唯一性也可先限制两因子再用此泛性质。两个箭头若有同一点对，由两图的单射性在两因子上相等，因此相等。由 range_pointMap_prod，图像是两个开图像沿投影的逆像的交，故开。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FEtaleCharts.lean&view=source&end=132#L123)

### L134 HasAtlas.isChartCovered

图册已经为每个域值点提供图及图内成员见证。将这两项作为 IsChartCovered 的字段。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FEtaleCharts.lean&view=source&end=135#L134)

### L137 IsChartCovered.prod

对域值点的两个分量分别取图，再取 EtaleChart.prod。由 range_pointMap_prod，点对属于所得图，坐标数为 $d+n$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FEtaleCharts.lean&view=source&end=139#L137)

### L141 EtaleChart.exists_locus_eq_inf

在 $a.R\otimes_k b.R$ 上取两图的泛点对。由 $X$ 分离，存在理想 $J$，使两点沿任一箭头变得相等当且仅当该箭头杀掉 $J$。令 $y$ 为商环上的共同点。其点映射单射，因为若两个商环箭头给相同 $y$，则合商映射后给相同泛点对。积图的单射性及商映射的满射性使原箭头相等。

商环箭头总是给交中的点。反过来，交中的点由积图的一条箭头给出对角点；该箭头杀掉 $J$，故唯一经商环分解。于是 $y$ 的图像是两开图像的交，因而开。沿 $b.R\to a.R\otimes_k b.R\to(a.R\otimes_k b.R)/J$ 用 $b.\mathrm{restrict}$，得到维数 $n$ 的图。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FEtaleCharts.lean&view=source&end=150#L141)

### L153 EtaleChart.nonempty_basis_kaehler

由图坐标 étale，它们也形式 étale。用 isBaseChange_of_formallyEtale，将多变量多项式环上的微分基沿坐标映射延拓，得到 $a.R$ 上的 Kähler 微分基。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FEtaleCharts.lean&view=source&end=155#L153)

### L160 EtaleChart.exists_eq_iff_coordinate_eq

记 $R=a.R$、$P=k[X_i]$。由形式非分歧性，取 $R\otimes_P R$ 中的 elem，其乘法像为 $1$，且 $(s\otimes1)\mathrm{elem}=(1\otimes s)\mathrm{elem}$ 对每个 $s\in R$ 成立。将 elem 写成有限纯张量和，取同一表达式在 $R\otimes_k R$ 中的元素 $e$。给定 $\chi$，记其在两因子的限制为 $p,q$。由图点映射单射，要判定的点相等恰是 $p=q$。若相等，则坐标相同，且 $\chi(e)=p(1)=1$。反过来，坐标相同使 $p,q$ 在 $P$ 上相容，其张量配对把 elem 的两种乘法送成 $p(s)\chi(e)=q(s)\chi(e)$。由 $\chi(e)$ 为单位可消去，得 $p=q$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FEtaleCharts.lean&view=source&end=169#L160)

### L172 EtaleChart.locus_comap

对任一测试点 $z$，若它是 $y$ 沿某箭头的像，由自然性，$u(z)$ 是 $a$ 的点沿此箭头的像。反过来，若有箭头使 $u(z)$ 是该图点的像，由自然性它也等于 $y$ 沿同箭头所得点的 $u$ 像，再用 $u$ 逐对象单射。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FEtaleCharts.lean&view=source&end=173#L172)

### L177 EtaleChart.comap

沿用 $a$ 的图环和 étale 坐标，改取 $Y$ 中给定点 $y$。若两箭头给同一个 $Y$ 点，施加 $u$ 后得到同一个 $X$ 图点，由 $a$ 的图点映射单射而相等。由 locus_comap，图像是开图像沿 $u$ 的逆像，故开。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FEtaleCharts.lean&view=source&end=178#L177)

### L183 IsChartCovered.comap

对 $Y$ 的域值点 $y$，在开子函子 $\operatorname{range}u$ 中用 exists_chart_le 取得含 $u(y)$ 的图，且泛点属于 $\operatorname{range}u$。选泛点在 $Y$ 的原像，用 EtaleChart.comap 形成 $Y$ 的图。由 locus_comap，该图包含 $y$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FEtaleCharts.lean&view=source&end=185#L183)

### L189 IsCharting

要求 $V$ 在 Zariski 意义下局部覆盖 $X$。并要求对每一个闭合类 $P$，若所有坐标均为单位的 étale 图的自由阿贝尔可表函子均在 $P$ 内，则 $V$ 的自由阿贝尔函子也在 $P$ 内。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FEtaleCharts.lean&view=source&end=191#L189)

### L194 HasAtlas.exists_isCharting

对原图册中每张图及每个坐标子集，将子集里的坐标加 $1$，再倒置移动后所有坐标的乘积。平移保持 étale 性，因为在 etale_polyEval_iff 的提升问题中，可将指定的新坐标值减去同样的常数，再应用原图的条件。倒置乘积后每个坐标都是单位。

令 $V$ 为这些新图像的并。对任一域值点先选原图表示它，再恰移动在该点为零的坐标。移动后的坐标值都非零，故乘积是单位，该点属于对应新图。由 isLocallyEverything_of_open_cover 得 $V$ 的局部覆盖性。

给定所述闭合类，考虑所有包含于某张新图的图像。每张这样的图，其泛点在该新图内，故可从新图沿表示泛点的箭头限制到其图环，取得单位坐标。于是此图的自由阿贝尔函子属于该类。两个图像的交由 EtaleChart.exists_locus_eq_inf 仍表示成图，而且仍包含于原来的一张新图内。每张新图本身也在这族中，因此由 IsClosedClass.freeAb_iSup 得 $\mathbf Z[V]$ 属于该类。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FEtaleCharts.lean&view=source&end=205#L194)
