# 齐次坐标及其代数关系

### L18 CutsOutLocus.IsHomogSolution

给定两个 $k$-代数中的坐标族 $g$ 和 $v$，遍历 $k$ 上各个次数的齐次多项式 $F$。若 $F$ 在 $g$ 处取值为零总能推出它在 $v$ 处取值为零，就称 $v$ 满足 $g$ 的齐次关系。这定义了 `IsHomogSolution k g v`。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=19#L18)

### L23 CutsOutLocus.evalForms

对每个 $j$，用相应的线性齐次多项式 $\Lambda_j$ 在坐标族 $v$ 上作代数求值，收集为一个向量。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source#L23)

### L25 CutsOutLocus.aeval_smul_of_isHomogeneous

齐次次数 $n$ 的每个单项式恰有 $n$ 个变量因子（计重数）。逐坐标乘 $u$ 后每项多出因子 $u^n$，从和中提出即得公式。这是 eval₂_mul_of_isHomogeneous。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=26#L25)

### L28 CutsOutLocus.IsHomogSolution.of_ker

设齐次多项式 $F$ 在 $g$ 上为零。求值和代数同态复合相容，因此 $F(\phi\circ v)=0$ 说的是 $\phi(F(v))=0$。核包含推出 $\psi(F(v))=0$，这正是 $F(\psi\circ v)=0$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=30#L28)

### L32 CutsOutLocus.IsHomogSolution.map

在 of_ker 中令第一条映射为恒等同态。任何同态都将零送为零，故相应的核包含成立。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=33#L32)

### L35 CutsOutLocus.IsHomogSolution.smul

先用 IsHomogSolution.map 得到 $\phi\circ v$ 满足这些齐次方程。度数为 $n$ 的方程在缩放后乘 $u^n$，原值为零仍为零。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=36#L35)

### L38 CutsOutLocus.evalForms_map

逐个 $\Lambda_j$ 应用 comp_aeval_apply，代数同态可以移到求值之后，给出所述向量等式。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=39#L38)

### L41 CutsOutLocus.evalForms_smul

每个 $\Lambda_j$ 都是一阶齐次，故由 aeval_smul_of_isHomogeneous 缩放因子为 $u^1=u$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=42#L41)

### L44 CutsOutLocus.IsHomogSolution.aeval_eq_zero_of_transcendental

把 $F$ 写成有限的齐次分量之和 $\sum_n F_n$。由齐次缩放，$F(tg)$ 是以 $t$ 为变量、以 $F_n(g)$ 为 $n$ 次系数的多项式值。因 $t$ 在 $B$ 上超越，多项式在 $t$ 处为零迫使每个系数都为零。由 h，各 $F_n$ 也在 $v$ 上为零，求和得 $F(v)=0$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=51#L44)

### L53 CutsOutLocus.IsHomogSolution.refl

对原坐标族自身，每条形如“若 $F(v)=0$，则 $F(v)=0$”的齐次方程都成立。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source#L53)

### L55 CutsOutLocus.isIntegralElem_of_valuationSubring

用 $f$ 将 $L$ 视为 $A$ 代数。$A$ 在 $L$ 中的整闭包是包含 $A$ 像的所有赋值子环的交（eq_iInf_of_isIntegrallyClosedIn）。假设使 $x$ 属于每个这样的子环，故它在整闭包中。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=58#L55)

### L63 CutsOutLocus.IsNoetherNormalization

第一项说形式变量满足 $\Lambda(g)$ 的每条齐次关系，因而这些关系只能是零多项式。第二项要求对任意 $k$ 代数到域的映射 $\phi$，若齐次解 $v$ 的全部 $\Lambda_j(v)$ 有给定的像原 $p_j$，则每个 $v_i$ 都在 $\phi$ 下整。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=65#L63)

### L69 CutsOutLocus.exists_algHom_comp_eq_of_integral

$\ker\psi$ 是素理想。由 $\phi$ 整且 $\ker\phi\subseteq\ker\psi$，lying-over 给出 $C$ 中位于 $\ker\psi$ 之上的素理想 $\mathfrak q$。于是 $C/\mathfrak q$ 是 $A/\ker\psi$ 上的整扩张，$\psi$ 在后者给出到 $L$ 的嵌入。因 $L$ 代数闭，IsAlgClosed.lift 将这嵌入延伸到 $C/\mathfrak q$。与商映射复合得 $\chi$，它在 $A$ 上按构造等于 $\psi$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=76#L69)

### L84 CutsOutLocus.exists_galois_hull

令 $K=\operatorname{Frac}A$。各 $g_i$ 对 $A$ 整，因此对 $K$ 代数。指标有限且特征为零，在 $L$ 中含所有 $g_i$ 的有限代数部分取有限 Galois 扩张 $N/K$。令 $B$ 为 $A$ 在 $N$ 中的整闭包。有限扩张的正规 Noether 整环整闭包有限性给出 $B$ 对 $A$ 模有限，$B$ 的分式域为 $N$。限制把 $\operatorname{Gal}(N/K)$ 与 $\operatorname{Gal}(B/A)$ 识别。若 $B$ 的元素固定于所有这些自同构，它在 $K$ 中且对 $A$ 整，故由 $A$ 整闭属于 $A$。反向显然。取 $B\subset N\subset L$ 及 $g_i$ 在 $B$ 中的原像即可。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=93#L84)

### L98 CutsOutLocus.exists_isNoetherNormalization

**选线性式。** 起初取所有坐标变量，显然其公共零点在所有齐次解中只有零。对保持此性质的线性式数量作归纳。数量为零与给定非零解 $g$ 矛盾。若所得线性式在 $g$ 上的值已有一个非零齐次关系 $f$，因 $k$ 特征零而无限，可取向量 $a$ 使 $a_0f(a)\ne0$。把其余线性式改成 $\Lambda_i-a_i a_0^{-1}\Lambda_0$。若一齐次解在这些新式上全为零，原先的值向量就是 $\lambda a$。将 $f$ 与原线性式复合得到 $g$ 上的齐次关系，故此解满足 $0=f(\lambda a)=\lambda^{\deg f}f(a)$。这给出原值向量为零，进而该解为零，于是可以应用归纳假设。若没有非零齐次关系，当前线性式即满足第一项，其中 $\Lambda_0(g)\ne0$ 由考察第一变量得到。用单位缩放 $g$ 只给各齐次求值乘一个可逆幂，齐次方程的集合不变。
 
**整性。** 给定域值解 $v$，各 $\Lambda_j(v)$ 都在 $\phi$ 的像内。任取含此像的赋值子环 $V$；如果有某坐标赋值大于 $1$，取最大者 $v_i$。用 $v_i$ 将全向量归一化，坐标都在 $V$ 且第 $i$ 项为 $1$。由齐次缩放及求值与映射相容，约化到剩余域后仍满足 $g$ 的齐次方程。每个线性式的值因除以 $v_i$ 而落在极大理想，故约化解的这些值全为零。公共零点性质迫使整个解为零，与第 $i$ 项为 $1$ 矛盾。因此每个 $v_i$ 都在所有这样的 $V$ 内，由赋值子环判据得到整性。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=125#L98)

### L130 CutsOutLocus.IsNoetherNormalization.exists_galois_closure

**构造。** 在 $L(t)$ 的代数闭包 $\Omega$ 中取超越元 $t$。以 $X_j\mapsto\Lambda_j(tg)$ 将 $A=k[X_0,\dots,X_d]$ 映入 $\Omega$。若有多项式关系，按次数用超越性分离成 $\Lambda(g)$ 的齐次关系；正规化的第一项迫使所有分量为零，所以该映射单射。由正规化的第二项，$tg$ 的各坐标对 $A$ 整。应用 exists_galois_hull，得到有限的 $A$ 代数 $B\subset\Omega$ 和其中的坐标 $x$，其像为 $tg$。令 $G=\operatorname{Gal}(B/A)$，$b_\sigma=\sigma(x)$。自同构固定 $A$，故各 $b_\sigma$ 有同样的线性式值 $X_j$，且保留 $g$ 的齐次方程。
 
**几何点。** 先在 $\Omega$ 中把 $b_\sigma$ 的坐标除以 $t$。这些向量仍为齐次解，线性式值回到 $\Lambda(g)$，故按正规化对 $L$ 整。$t$ 在 $L$ 的代数闭包部分上仍超越。因此，对全部 $b_\sigma$ 坐标的任一多项式关系，代入 $t$ 乘归一化坐标并按次数分离，可知其每个齐次分量各自为关系。于是 $u\phi(b_\sigma)$ 保留全部关系，即使 $u=0$ 也成立。由 $X_j=\Lambda_j(b_1)$ 及 $B$ 对 $A$ 整，$B$ 对坐标生成的代数亦整。用 exists_algHom_comp_eq_of_integral 延伸这些坐标值为 $\chi:B\to K$，满足 $\chi(b_\sigma)=u\phi(b_\sigma)$。假设的线性式等式给出 $\psi$ 与 $\chi$ 在 $A$ 上相同。
 
对任意 $a\in B$，不变量环等于 $A$，故 $\prod_{\tau\in G}(T-\tau(a))$ 的系数在 $A$。以 $\psi(a)$ 代入，通过共同的 $A$ 映射得到零。故对每个 $a$ 有某个 $\tau$ 使 $\psi(a)=\chi(\tau a)$。这些等化子是有限多个 $k$ 线性子空间，其并覆盖 $B$；因 $k$ 无限，Subspace.exists_eq_top_of_iUnion_eq_univ 给出一个等化子就是全空间。用该 $\tau$ 同时代入所有 $b_\sigma$，便得 $\psi(b_\sigma)=u\phi(b_{\tau\sigma})$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=169#L130)

### L180 IsUnimodCoords

要求 $v$ 是给定线丛的齐次坐标，且至少一个 $v_i$ 是单位。这后一条件提供可用的归一化图。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source#L180)

### L183 IsUnimodCoords.exists_chart_coords

线丛的坐标开覆盖给出 $x$ 落入其中一个图。用该开条件及 étale 图覆盖的 exists_chart_le，选择位于该开子函子内的一张 étale 图，且其点经某个 $\kappa$ 映为 $x$。取该图点上以选定指标归一化的过渡坐标，即线丛的齐次坐标；归一化条目是单位。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=188#L183)

### L193 IsUnimodCoords.exists_unit_smul_eq

取 $v_i$ 为单位的指标。$v$ 的齐次坐标条件使点落在第 $i$ 图。对同一点的 $w$，在该图也有 $w_i$ 为单位，且对每个 $j$，$w_j/w_i=v_j/v_i$ 均为同一个过渡函数。于是单位 $u=w_iv_i^{-1}$ 逐坐标满足 $uv=w$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=195#L193)

### L201 IsUnimodCoords.map_unit_smul

对 $v$ 的单位坐标选一图。沿 $\phi$ 基变换，齐次坐标的过渡关系仍成立，且单位坐标仍为单位；再乘单位 $u$ 保持这些图和比值，得到所述齐次坐标。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=203#L201)

### L205 IsUnimodCoords.comp

在 map_unit_smul 中取目标单位为 $1$，去掉恒等缩放。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=206#L205)

### L208 IsUnimodCoords.ext

选向量 $v$ 的单位指标。两点都落在该射影图，且每个坐标比相同。投影嵌入的 eq_of_isHomogCoords 给出底层态射相等，OverMorphism.ext 转为所需的点相等。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=210#L208)

### L216 IsUnimodCoords.exists_descend_of_injective

由 $g=g_i\phi(v)$ 及 $g$ 有一单位坐标，$g_i$ 是单位。比较第 $i$ 项，得 $\phi(v_i)=1$，再由单射得 $v_i=1$。因此 $v$ 在 $A$ 上定义一个射影点。沿 $\phi$ 基变换，该点与 $\xi$ 的射影像有成比例的齐次坐标，所以相等，因而经闭嵌入分解。闭嵌入的分解判据化为其拉回理想被求值杀死；这在沿 $\phi$ 映射后成立，由 $\phi$ 单射在 $A$ 中已成立。故 $v$ 所给射影点来自 $Y$ 的点 $x$。由坐标相等判据，$x$ 沿 $\phi$ 的像就是 $\xi$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=226#L216)

### L228 IsUnimodCoords.exists_universal_chart

若 $g_i=0$，齐次方程 $X_i$ 会迫使 $v_i=0$，故 $g_i\ne0$。令 $D$ 为多项式环按在 $g/g_i$ 处求值的核取商，记 $j:D\hookrightarrow F$ 为诱导嵌入。归一化坐标 $[X_j]$ 乘回 $g_i$ 后给 $g$，所以由 exists_descend_of_injective 降下 $\xi$，得到 $D$ 上带这些坐标的点 $y$。对每个 $d\in D$ 选择多项式代表，并以 $X_i$ 将它齐次化，得 $G(d)$；在第 $i$ 坐标为 $1$ 时它与代表同值。
 
给定齐次解 $w$ 且 $w_i$ 为单位，归一化后求值。任一在 $g/g_i$ 上为零的多项式，经齐次化在 $g$ 上为零，所以也在 $w$ 上为零；反归一化只乘一个单位幂。因此求值下降为 $\phi:D\to C$，$\phi(d)$ 与 $G(d)(w)$ 相伴。$y$ 的坐标经 $\phi$ 后正是 $w/w_i$，再乘单位 $w_i$ 即得所要求的 $w$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=242#L228)

### L244 IsUnimodCoords.exists_function_const

对每个包含 $k$ 像的 $F$ 中赋值子环，取 $g$ 中赋值最大的坐标，将 $g$ 除以该非零坐标，所得向量处处在赋值子环内。借 exists_descend_of_injective，$\xi$ 降到此子环。由 $f$ 的自然性，$f(\xi)$ 的坐标也在该子环。用整性的赋值判据与 $k$ 代数闭，得其等于某个 $c\in k$ 的像。再用任一单位坐标的 exists_universal_chart。该图的环单射到 $F$，故其普遍点上 $f$ 的坐标也等于 $c$。对其他齐次解及带此解的点，利用普遍图提供的映射和齐次坐标唯一性，这个等式沿基变换给出 $f(x)=c$ 的像。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=255#L244)

### L257 IsUnimodCoords.exists_mem_open_of_isUnit

取 $g$ 的单位坐标 $i$ 及 exists_universal_chart。开子函子的基本开邻域引理在普遍图中给出一个元素 $d$，其像在 $\xi$ 处为单位，且 $d$ 可逆的图点都属于 $V$。令 $b=G(d)X_i$。因相伴性的单位判据及 $g_i\ne0$，$b(g)\ne0$。对任意满足齐次方程的 $w$，若 $b(w)$ 为单位，则 $w_i$ 和 $G(d)(w)$ 都为单位。于是可用普遍图，并且 $d$ 在该图的特化中为单位。得到的点落在 $V$ 内且具有坐标 $w$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FHomogeneousCoords.lean&view=source&end=262#L257)
