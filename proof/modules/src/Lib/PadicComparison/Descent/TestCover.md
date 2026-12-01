# p 进测试环的覆盖与平坦基变

### L23 exists_cell_over

令 $L=B_{\mathfrak m}$。取 $L$ 的全分式环的一个素点剩余域，再取其代数闭包 $K$。因 $p$ 在 $B$ 上正则，它在 $L$ 仍是非零因子，在全分式环乃至 $K$ 中成单位。用 IsLocalRing.exists_factor_valuationRing 将 $L\to K$ 分解为到赋值子环 $U\subseteq K$ 的局部同态及包含。$\mathfrak m$ 中元素在 $U$ 的像为非单位。

以自然数的 hyperfilter 取 $U$ 的超幂 $G$。任意两个代表序列逐坐标的整除关系至少一个方向成立，超滤性质选出几乎处处成立的方向，分量上的商给出 $G$ 中的整除，所以 $G$ 是预赋值环。$p$ 在 $G$ 上正则，因为可在 $U\subseteq K$ 逐坐标消去 $p$。此外，若来自 $z\in\mathfrak m$ 的常序列在 $G$ 可逆，则代表逆元的序列在某个坐标已给出 $z$ 的像的逆元，与局部性矛盾。

令 $W$ 为 $G$ 的 $p$ 进完备化。为证 $G\to W$ 满射，对任意序列方程 $x_j-px_{j+1}=c_j$ 选 $c_j$ 在超幂中的代表。第 $k$ 坐标取有限和 $\sum_{i=j}^{k-1}p^{i-j}c_i(k)$。对固定 $j$，该方程在 $k>j$ 时成立，余有限集属于 hyperfilter，故超幂中有解。由 isPrecomplete_of_shiftDiff_surjective 与 AdicCompletion.of_surjective_iff 得满射，因而 $W$ 保有整除可比性。$p$ 的正则性传到完备化（isSMulRegular_completion）。若 $W$ 是零环，则 $p$ 的像等于 $1$，在模 $p$ 的第一层即推出 $p$ 在 $G$ 中整除 $1$，与 $p\in\mathfrak m$ 的像非单位矛盾。若 $ab=0$ 且 $b\ne0$，各 $p^n$ 正则，故 $a$ 不能整除任何 $p^n$。整除可比性给出 $p^n\mid a$ 对所有 $n$ 成立，由分离性得 $a=0$。

$U$ 是代数闭域中的整闭赋值子环，满足测试环条件。测试环条件经直积和所用满射传到 $W$。结合上述整环性、$p$ 进完备性及 $p\ne0$，得到 IsCell。最后 $G\to W$ 是局部同态，所以 $B\to G\to W$ 仍将 $\mathfrak m$ 中的元素送为非单位。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FTestCover.lean&view=source&end=50#L23)

### L55 exists_padicTest_cover

设 $B$ 有一个测试点。任取测试点 $z:B\to\prod_jD_j$，逐分量处理。用 exists_isSolutionClosed 将各 $B\to D_j$ 延拓到同一个以解的名称为变量的多项式环，再取其商 $P/\mathfrak q_{z,j}$。该商嵌入 $D_j$，且对于 IsSolution 定义的几类方程，凡能在目标中求解的，也能在商中求解。商从 $D_j$ 继承整环性，解方程性质把整除反映回商，所以继承整除可比性及 $p$ 进分离性。$p$ 进 Cauchy 序列在 $D_j$ 有满足 $\forall n,\ p^n\mid x_n-x$ 的极限，故该方程组在商中也可解。测试环条件及 $p\ne0$ 沿嵌入取得，所以每个商都是一个 cell。 [延拓到对方程解封闭的子环](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FTestEnvelope.lean#l34-envelopeexists_issolutionclosed)

令全体这样的 cell 商作一个直积测试。指标集非空，因为起初给出了一个测试点和其非空分量集。$B$ 的各个到商的结构映射给出通用点。对任意 $z$，要映入目标的第 $j$ 分量，先投影到 $P/\mathfrak q_{z,j}$，再取它到 $D_j$ 的嵌入。逐分量与通用点复合正是 $z$，故所得环同态也相容于 $O_C$ 的结构映射，是测试态射。由此得逐点满射。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FTestCover.lean&view=source&end=67#L55)

### L69 类型类实例 L69

测试态射的数据正是测试的直积环之间的 $O_C$-代数态射，因此任一底层代数态射都给出原范畴的态射。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FTestCover.lean&view=source#L69)

### L73 FP.isClosedClass

FP 说基变映射在所有次数双射。把它代入 Devissage 给出的闭类公理，零对象情形以及短正合序列中子对象已满足时对中间项和商项的等价，分别就是 devissage.isClosedClass 的两部分。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FTestCover.lean&view=source&end=74#L73)

### L79 isAffinelyCovered_reprBy

对两点 $x,y:B\to R$，取由全部 $x(a)-y(a)$ 生成的理想。映到另一代数后两点相等当且仅当消去这些生成元，即该理想包含于核，给出分离性。覆盖点取 $\mathrm{id}_B$，各个 $B\to\iota(c)$ 均由它取像得到。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FTestCover.lean&view=source&end=81#L79)

### L88 IsAffinelyCovered.devissage_bijective

用 forall_bijective_iff_bijectiveUpTo 转为对每个截止级数的归纳，同时对所有仿射覆盖函子作归纳。零级无条件。若 $Y\circ\iota$ 在每个对象都无点，自由阿贝尔群函子为零，直接用闭类的零对象公理。

否则取有点处。设 $y\in Y(B)$ 是给定的覆盖点。用 HasCoveringPoints 取 $\eta:B\to\iota(c)$，使它生成 $B$ 的所有测试点。复合 $h_{\iota(c)}\to h_B\to Y$ 记为 $q$。逐点满射使限制后的像子函子等于全函子。充分忠实性将覆盖的限制识别为 $h_c$，故已知其自由阿贝尔群对象满足所有次数要求。

对每个 Čech 纤维幂，两个点是环态射元组，用各坐标上的差生成的理想给出分离性。设纤维幂有 $m+1$ 个因子。先取 $\iota(c)$ 的 $m+1$ 重代数余积，用其各因子的包含与 $\eta$ 生成 $Y$ 中的各个点。按 $Y$ 的分离性为每对点取等同理想，并用它们的和取商。商上的通用元组各分量在 $Y$ 中同像。任一纤维幂点先给出余积上的态射，再因各分量同像而杀掉这些理想，故经此商分解。这给出纤维幂的仿射覆盖。由归纳假设它们满足低一级的双射性。用 cech_descent_step 将覆盖和纤维幂的结论传到 $q$ 的像，再用该像包含的核短正合列，核为零，推出 $Y\circ\iota$ 的自由阿贝尔群对象满足高一级。归纳完成。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FTestCover.lean&view=source&end=108#L88)

### L113 IsAffinelyCovered.hasFlatBaseChange

对基变比较应用 IsAffinelyCovered.devissage_bijective。基变已有 devissage 公理，可表函子生成的自由阿贝尔群满足已知的基变双射性（freeAb_reprBy）。因此结论正是 FP。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FTestCover.lean&view=source&end=114#L113)

### L116 hasFlatBaseChange_of_iso_reprBy

由 isAffinelyCovered_reprBy 和 IsAffinelyCovered.hasFlatBaseChange 得可表函子限制后的结论。对给定同构施 freeAb 后仍为同构，用 FP.isClosedClass 的同构不变性传到 $Y$。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FDescent%2FTestCover.lean&view=source&end=117#L116)
