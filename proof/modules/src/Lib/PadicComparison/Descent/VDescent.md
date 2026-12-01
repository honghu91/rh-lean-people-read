# 完美环上的几乎上同调与 v 下降

### L28 MaxIdealTensor.isTorsionFree_of_isReduced

任取非零标量 $t\in\mathcal O^\flat$。对 $S$ 上乘 $t$ 的核包含与乘法组成的正合列，左张量 $\mathfrak m$ 后仍正合，因为赋值环的极大理想平坦。只须证明张量后的核包含为零。任取纯张量 $m\otimes x$，其中 $tx=0$。用 exists_smul_eq 写成 $m=sc$，其中 $s$ 有正幂被 $t$ 整除。于是 $sx$ 的一个正幂为零，由 $S$ 约化得 $sx=0$。张量平衡给出 $m\otimes x=c\otimes sx=0$，纯张量生成即得所求的单射性。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FVDescent.lean&view=source&end=33#L28)

### L38 exists_faithfullyFlat_padicTest

写 $\pi=p^\flat$。取 $W(V)$ 的常数系数，再映到 $V$ 的剩余域。$\theta$ 的核由 $\xi$ 生成，而其在剩余域中的像为零，因为 $\pi$ 在 $V$ 中是非单位。因此该映射与 $A_{\inf}\to\mathcal O_C$ 相容，给出 $\mathcal O_C\otimes_{A_{\inf}}W(V)\to k(V)$，其核是含 $p$ 的素理想。由 $\pi$ 在 $V$ 上正则，Witt 环的基变换中乘 $p$ 仍单射。对该素理想应用胞环引理，得到到一个胞环 $W$ 的映射，将核中的元素都送为非单位。 [Witt 环基变换后乘法正则](/proof/notes?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean#l494-issmulregular_tensor_witt) · [素理想上的胞环](/proof/notes?file=src%2FLib%2FPadicComparison%2FDescent%2FTestCover.lean#l23-exists_cell_over)

取以这个胞环映射为唯一分量的试验对象 $c$。由 homTiltIso 和该点的满射性，得到 $\mathcal O^\flat$ 代数同态 $\phi:V\to c^\flat$ 及 Witt 基变换上的兼容式。$V/\ker\phi$ 是赋值环，且因核为素理想而是整环。它到 $c^\flat$ 的诱导映射单射，故目标作为该赋值环上的模无挠，从而平坦。若某个 $v$ 在 $V$ 中为非单位，而它的 $\phi$ 像为单位，则取 $1\otimes[v]$，其中 $[v]$ 是 Teichmüller 提升。此元素属于到 $k(V)$ 的映射之核，但由上述兼容式及 thetaIso，它在胞环中的像是单位，矛盾。因此诱导映射局部，由平坦局部同态的判据忠实平坦。最后，若 $\phi(y)=0$，在 $V$ 中比较 $\pi$ 与 $y$ 的整除性；若 $y\mid\pi$，则 $\phi(\pi)=0$，与试验对象倾斜环中 $\pi$ 正则矛盾。因此 $\pi\mid y$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FVDescent.lean&view=source&end=60#L38)

### L62 类型类实例 L62

两层 $S$ 都用通常的 $S$ 标量作用。标量塔恒等式 $(ab)x=a(bx)$ 就是原 $S$ 模结构的结合律，由标准实例给出。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FVDescent.lean&view=source#L62)

### L66 tensorPush

在每个 $D\in C$ 上取 $f\otimes\operatorname{id}_{\Phi(D)}$。张量函子的自然性把这些分量组成系数变换；线性映射的和在各纯张量上变为系数变换的和，故对 $f$ 可加。再复合 pushHom 得到其诱导的上同调映射。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FVDescent.lean&view=source&end=67#L66)

### L69 tensorPush_comp

逐个系数对象，$(g\circ f)\otimes1=(g\otimes1)\circ(f\otimes1)$，由纯张量生成验证。对系数变换用 push_comp 即得结论。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FVDescent.lean&view=source&end=70#L69)

### L74 eq_of_tensorPush_eq

每个 $\Phi(A)$ 上张量后，假设 i 给出左端单射，张量右正合性用 e 和 s 给出中间正合及右端满射。因此这些系数函子组成短正合列，取其协变上同调长正合列。进入 $H^n(K,M\otimes\Phi)$ 的前一项在正次数时为度 $n-1$ 的 $M''$ 上同调，由 h 消失。度零使用长正合列起始处的零项。故 tensorPush $f$ 单射，由两像相等推出 $z=y$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FVDescent.lean&view=source&end=79#L74)

### L84 exists_repr_cech

取 $m+1$ 份 $d$ 沿同一个 $b\xrightarrow\phi d$ 的宽推出 $D$，PerfectAlg.closed_under_widePushoutShape 保证 $D$ 完美。各标号嵌入 $d\to D$ 复合 $\phi$ 后相等，所以给出 $D$ 上的 Čech 点。对任意测试代数，一族具有相同 $b$ 限制的 $d$ 点按推出泛性质唯一延拓为 $D$ 的点。ι_desc 与按嵌入判等分别证明两个方向互逆。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FVDescent.lean&view=source&end=89#L84)

### L93 relFreeAbOfHom

先取各测试代数 $D$ 上限制映射 $\operatorname{Hom}(d,D)\to\operatorname{Hom}(b,D)$ 的像，再把相应生成元在 $\mathbb Z[\operatorname{Hom}(b,D)]$ 中商掉。像在后复合下封闭，因而得到相对自由阿贝尔群函子。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FVDescent.lean&view=source#L93)

### L98 one_tmul_eq_zero_of_tensorPush

令 $Q=\operatorname{relFreeAbOfHom}(\phi)$。自由可表部分满足平坦基变换；像函子的 Čech 分辨率逐层可表，由上一引理得到同一结论；相对自由群的短正合列再将结论传给 $Q$。因此对平坦扩张 $V\to A$，张量与此上同调的比较映射为同构。逐对象用 cancelBaseChange 把 $v\otimes m\mapsto1\otimes(v\otimes m)$ 识别为先沿 $V\to A$ 推送，再取自然的基变换同构。由推送的复合律，$1\otimes x$ 在比较映射下的像是题设零类的推送，故为零。由比较映射单射得 $1\otimes x=0$。 [张量上同调的平坦基变换](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FTensorCohomology.lean#l45-tendevissage) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FVDescent.lean&view=source&end=108#L98)

### L110 类型类实例 L110

将 $V\to S$ 与 $S\to a$ 复合，所得环同态定义 $V$ 在 $a$ 上的代数结构。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FVDescent.lean&view=source#L110)

### L112 类型类实例 L112

使用刚定义的复合结构。经 $S$ 作用与直接经 $V$ 的复合结构作用一致，由 IsScalarTower.of_compHom 得标量塔。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FVDescent.lean&view=source#L112)

### L116 perfectAlmostCoeff

给 $D\otimes_{\mathcal O^\flat}(N\otimes_{\mathcal O^\flat}\mathfrak m)$ 赋予从 $D$ 因子来的 $S$ 线性结构。对态射在 $D$ 因子用给定同态，后两因子取恒等。恒等和复合律在纯张量上成立，故定义函子。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FVDescent.lean&view=source&end=117#L116)

### L124 exists_maximal_tensorPush_ne_zero

以包含为序排列所有使 $z$ 的推送仍非零的代数映射所实现的整除关系；恒等映射给出非空性。对一条非空链，为每个链元 $t$ 选择实现者 $\psi_t:a\to B_t$。令 $P=\prod_tB_t$，局部化于最终等于 $1$ 的元构成的乘法集 $M$。$P$ 的 Frobenius 逐分量双射，$p$ 次根保持最终等于 $1$，故 $M^{-1}P$ 的 Frobenius 满射；局部化仍约化，故完美。把所有 $\psi_t$ 合到 $P$ 再送入局部化。若类在局部化后为零，由 one_tmul_eq_zero_of_tensorPush 和局部化的零判据，某个 $s\in M$ 杀死 $P$ 上的类。取满足 $s_t=1$ 的链元再投影，得到 $\psi_t$ 杀死 $z$，矛盾。

若某链元关系含 $(f,g)$，则从该元起每个 $\psi_t(f)$ 都整除 $\psi_t(g)$。取指示元 $e$，在满足整除的坐标值为 $1$、其他坐标为 $0$。于是 $e\in M$，逐坐标有 $\psi(f)\mid e\psi(g)$，所以局部化后 $\psi(f)\mid\psi(g)$。得到链的上界，Zorn 引理给出极大关系。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FVDescent.lean&view=source&end=144#L124)

### L149 exists_perfect_valuationRing_factor

先证 $\ker k$ 为素理想。它是适当理想，因为 $k$ 的线性映射非零。若 $k(x)k(y)=0$，由 T' 比较整除性，则被整除的一方的平方为零，完美的 $b$ 约化，故至少一方为零。商整环 $D=d/\ker k$ 完美，因为 Frobenius 满射性由 $d$ 下降而单射性来自约化性。设 $u:a\to D$ 为 $\psi$ 的复合映射。取 $V\subset D$ 为像的饱和，即存在非零像元素 $v$ 使 $vy$ 仍在像中的那些 $y$。若 $v y\in u(a)$，取 $w^p=y$，则 $(vw)^p=v^{p-1}(vy)\in u(a)$。因 $a$ 完美，右边在像中有 $p$ 次根。$D$ 中 Frobenius 单射，故 $vw\in u(a)$，即 $w\in V$。因此 $V$ 完美。

解释赋值性时，写 $y=r/v$ 和 $z=r'/v'$，四个分子分母都在像中且分母非零。用 T 比较 $rv'$ 和 $r'v$，再映到商中。若二者任一个整除另一个，存在见证 $w\in D$；被除的一项非零时乘这项就把 $w$ 送进像，故 $w\in V$。含零的情形由零元的整除关系直接处理。消去分母即得 $y\mid z$ 或 $z\mid y$。于是 $V$ 为赋值整环。将 $u$ 的值域限制到 $V$，再包含到 $D$ 并应用 $k$ 诱导的核商映射，给出所需线性分解。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FVDescent.lean&view=source&end=167#L149)

### L172 tensorPush_quotient_ne_zero

对每个完美系数代数 $D$，$a\to a/I$ 左张量对应系数模后仍满射。右正合性把其核识别为 $I\otimes_S(D\otimes(N\otimes\mathfrak m))$ 的像，只须对纯张量 $y\otimes w\otimes n\otimes m$ 检验该像为零。写 $m=sc$，其中 $s^k$ 被 $\pi$ 整除。若 $I\subset\pi a$，$y$ 已有 $\pi$ 因子；若 $\pi a$ 根式，由 $\pi\mid s^k$ 得 $\pi\mid s$ 在 $a$ 中成立，并将 $s$ 移到 $a$ 因子。两种情形都用张量平衡把 $\pi$ 移到 $n$，由 hN 得零。因此系数自然变换逐对象双射，诱导上同调同构，非零类仍非零。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FVDescent.lean&view=source&end=180#L172)

### L185 faithfullyFlat_descent

令 $E(D)=a\otimes_S D$，它由 perfectRing_tensor 仍为完美 $S$ 代数。自然变换 $D\to E(D)$ 为右包含。对每个来自 $S$ 的生成点，其在 $E(D)$ 的像经 $d$ 分解，因为有 $k:d\to a$ 再接左包含。所以 $Q=\operatorname{relFreeAbOfHom}(i)$ 在此自然变换上的映射为零。用张量结合及 liftBaseChange，将沿 $\rho$ 的系数扩张写成先沿此自然变换，再把 $a$ 移作左系数因子的复合。系数推送和源上的拉回相容，故 $x$ 沿 $\rho$ 推送为零。由 one_tmul_eq_zero_of_tensorPush 得 $1\otimes x=0$，再用 $\rho$ 忠实平坦的 $1\otimes-$ 零判据推出 $x=0$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FVDescent.lean&view=source&end=199#L185)

### L203 perfectAlgAlong

沿 $\phi$ 把 $d$ 的结构同态改为 $b\to d$。完美性只涉底环的 Frobenius，沿用 $d$ 的见证即可。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FVDescent.lean&view=source#L203)

### L210 isCover_of_points

**换基。** 在完美 $b$ 代数中令 $i:b\to b'$ 为结构映射。对任一带 $b$ 点的完美 $\mathcal O^\flat$ 代数，沿该点给它 $b$ 代数结构，原来的 $b$ 点通过忘却函子恢复；与这个 $b$ 点相容的代数映射唯一提升。张量单位同构识别更换基环前后的系数，且能逐测试代数双向对应 $y$ 的像与 $i$ 的像。于是由 HasUnivPoints.isCohomEquiv_incl_iff 和 relFreeAb.isCohomEquiv_iff_subsingleton，只须证明对任意完美 $b$ 代数 $E$，以 $E\otimes_b$ 扩充系数的相对上同调在每个次数都为零。

**极大整除关系。** 对次数 $n$ 作强归纳，假设有非零类 $z$。选一个使 $z$ 的像仍非零的极大整除关系，由 $\psi:E\to B$ 实现。对给定的 $f,g$，在 $\psi(f),\psi(g)$ 上取两个完美仿射吹起图，使两种整除方向分别成立。两图的直积与交图给出短正合列，且对任意完美 $D$ 张量后左端仍单射。再张量 $\mathfrak m$，由平坦性保持正合。随后张量 $N$，左端仍单射，因为右端 $B_0\otimes_b D$ 完美约化，$\mathfrak m\otimes_{\mathcal O^\flat}(B_0\otimes_b D)$ 由 L28 无挠，故平坦。由低于 $n$ 的归纳假设和 L74，若两图上的像都为零，则 $B$ 上的类为零。故至少一图保持非零，其整除关系扩张原关系。由极大性，原关系中已有一个整除方向。 [保持基变换正合性的两个完美仿射图](/proof/notes?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean#l451-exists_perfect_blowup_charts)

**赋值环和试验。** 对 $B$ 上的非零像再选一次这样的极大关系，得到 $k:B\to B'$。因为复合后的类仍非零，$k$ 的线性映射非零。两条映射的像各自满足整除全序，故由 exists_perfect_valuationRing_factor 将复合线性地分解过一个完美赋值整环 $V$，推到 $V$ 的类仍非零。tensorPush_quotient_ne_zero 说明只要 $\pi=p^\flat$ 在 $V$ 中生成根式理想，就连取零商也会保留非零类，故此情形不可能。特别地 $\pi$ 非零且非单位。由 exists_faithfullyFlat_padicTest 取 $V\to c^\flat$，核包含在 $\pi V$ 中，核商到目标忠实平坦。先取核商，类仍非零。由 hy 将原来的 $b$ 点在 $c^\flat$ 上沿 $y$ 提升为 $b'$ 点，于是对核商到 $c^\flat$ 应用 faithfullyFlat_descent，得到同一个类为零。矛盾完成归纳，并由换基判据得到 v 覆盖结论。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FVDescent.lean&view=source&end=253#L210)
