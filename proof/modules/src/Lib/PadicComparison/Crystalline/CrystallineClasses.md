# 晶体比较中的根塔、平坦基变换与生成

### L25 Comparison.IsBijective.isBijectiveOn_of_rootSystems

对坐标数 $n$ 归纳。若 $n=0$，唯一表示条件 $H$ 表明 $h_T\to U$ 在每个测试代数上双射。由比较的闭合类对同构封闭，将 $h_T$ 上的双射传给 $U$。

若还有坐标，先只对 $t_0$ 添根系，得到在带扭转的站点上的纤维积 $U_1$ 及投影 $a:U_1\to U$。在每个测试点处，$a$ 的纤维是该点的 $t_0$ 值的根系。它是单位，故分别由 $l,l'$ 及 isBijective_of_fibres，两个站点上的投影均为上同调等价。对忘掉扭转后的 $U_1$，其余坐标有 $n-1$ 个。原见证 $x$ 连同 $r_0$ 给出 $T$ 中的点。给定 $U_1$ 的点和其余根系时，将该点自带的第一个根系接到其余根系前，用 $H$ 得到唯一的表示箭头。由此可对 $U_1$ 用归纳假设。

在带扭转的比较中，shortExact_induced 将忘掉扭转后的比较与其诱导项联系起来。将归纳所得的双射用 isBijective_induced 传至诱导项，再由该短正合列的二取三性质得 $U_1$ 上的比较双射。由比较拉回的复合律及两侧投影 $a$ 的上同调双射，消去沿 $a$ 的拉回，即得到 $U$ 上的比较。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineClasses.lean&view=source&end=43#L25)

### L50 hasCrysComparison_chart

设 $G=(\mathbf Q_{\ge0})^d$，令 $P=R[X_1,\ldots,X_d]$。构造 $P\to\mathcal O_C[G]$，将 $X_i$ 送到第 $i$ 个单位向量的单项式。以另一映射 $X_i\mapsto t_i$ 构造推出 $T=\mathcal O_C[G]\otimes_P B$。由 étale 对基变换稳定，$T$ 在 $\mathcal O_C[G]$ 上 étale，故由 hasCrysComparison_of_etale 得到可表函子 $h_T$ 的比较。给定 $B\to A$ 后，$d$ 个根系由 AddMonoidAlgebra.lift 和 Pi.monoidHomMulEquiv 等价于一条 $\mathcal O_C[G]\to A$。每个根系在 $1$ 上的值等于 $t_i$ 的像，恰是两条同态在 $P$ 上相容的条件，因为它们在 $R$ 和每个 $X_i$ 上一致。由张量推出的泛性质，存在唯一 $T\to A$ 实现这组数据。

在晶体测试上用 rootSystemsAreLines_crysTest。在 $p$ 进一侧用 isLine_rootSystems，almost 系数的无环性由 isAcyclicAt_almostCoeff 给出。该引理同时给出平坦基变换及 almost 系数下的线比较。对相关可表函子用 hasFlatBaseChange_reprFunctor，经 shortExact_induced 和 Ten.devissage.isClosedClass 将平坦基变换传给所用根系函子。两侧的倾斜均完美且相应元素正则，因此可用 CoeffCompBij.periodAlg_of_almostCoeff 将比较提升到周期环系数。这样具备 isBijectiveOn_of_rootSystems 的两侧线条件。各 $t_i$ 的单位性在任一测试求值下保持。由该引理，从 $h_T$ 上的比较推出原来图上的比较。 [从根系塔下降到原图](/proof/notes?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineClasses.lean#l25-comparisonisbijectiveisbijectiveon_of_rootsystems) · [从 almost 系数提升到周期环系数](/proof/notes?file=src%2FLib%2FPadicComparison%2FCrystalline%2FPeriodLifting.lean#l95-coeffcompbijperiodalg_of_almostcoeff) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineClasses.lean&view=source&end=76#L50)

### L81 FP.pdReduction_reprBy

对测试环 $D$，把一点 $y:G\to D/\mathfrak d(D)$ 加上每个 $g\in G$ 的任意提升 $x(g)\in D$，得函子 $L$。投影忘掉提升，逐对象满射，因为可逐个选商类代表。用 Devissage.bijective_range_of_cech，把平坦基变换归约到此投影的每级 Čech 函子。

给定级数，Čech 点是在同一个 $y$ 上的若干组提升。令 $P=S[X_{i,g}]$，变量由组号 $i$ 和 $g\in G$ 指标化。将 $X_{i,g}\mapsto g$，把系数沿 $S\to S/\mathfrak d(S)\to G$ 映射，得到满射 $P\to G$。取其核 $J$ 的 Envelope。对给定的 Čech 点，令变量取各组提升，得到 $P\to D$。约化后该映射等于 $P\to G\xrightarrow{y}D/\mathfrak d(D)$，因为在系数及每个变量上一致。故 $J$ 的像进入 $\mathfrak d(D)$，由 Envelope.existsUnique_lift 唯一延到包络。反过来，从包络的映射取各变量的像；包络将 $J$ 送入除幂理想，故在约化后经 $G$ 分解，所有组由此给出同一个 $y$。这两构造互逆，因提升值确定多项式同态，而约化后的值确定 $y$。每级因此可表，用 Ten.freeAb_reprBy 取得平坦基变换，再沿 Čech 消解推出结论。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineClasses.lean&view=source&end=99#L81)

### L107 crysComparison

将 $p$ 进测试送到其晶体加厚 $D$，再将标量限制到 $S$。用自然的系数箭头 $D\to B_{\mathrm{cris}}\otimes_{A_{\max}}D$，$x\mapsto1\otimes x$，与该站点函子组成比较。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineClasses.lean&view=source&end=109#L107)

### L113 toCrysPoints

对一个测试，先用 testToThickening 将其点转成加厚的除幂约化上的点，再用 $i$ 转至限制标量后按 $r$ 定义的约化。对复合自然变换施加 $V$，所得分量即所需点映射。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineClasses.lean&view=source&end=115#L113)

### L124 span_range_crysComparison_pull_eq_top

记 $A=A_{\max}$、$B=B_{\mathrm{cris}}$，并在 $S$ 的晶体测试上记 $N=\mathbf Z[V(D/\mathfrak d(D))]$。由于 $S$ 是以 $p$ 为一致化元的 DVR，$A$ 的 $p$-无挠性给出 $S$-平坦性。用 Amax.nonempty_adicBasis 取 $A$ 的 $p$ 进基，其坐标映射记为 $\lambda_i:A\to S$。构造 $L(D)=\widehat{A\otimes_S D}$，张量后 $p$ 的正则性由平坦性保持，完成仍 $p$-无挠。记完成映射为 $o_D$。由完成对完备环的泛性质和代数基变换伴随，$L$ 左伴随于限制标量。其同态对应先沿 $o_D$ 限制，再沿 $D\to A\otimes_S D$ 限制。自然性由这两规范映射的自然性给出。

先在每张局部图上，用 pdReduction_reprBy 和 pointMap_algBaseChange_unit_bijective 得到 $N$ 的平坦基变换。由 IsCharting 的闭合类性质推广到整个 $V$。晶体周期系数下，再用伴随比较 isBijective_of_adj。利用给定的 $i$ 为同构，将余下的点映射识别为 testToThickening 上的比较。在局部图上由 hasCrysComparison_chart 此比较双射，再由 IsCharting 推广。配合平坦基变换，得同构 $\theta_n$，从完成基变换系数的晶体上同调张量 $B$ 到所求周期上同调。

写 $X_n=H^n(N,D)$，其中 $D$ 为系数函子。令 $t_n$ 为 $A\otimes_S X_n$ 到未完成基变换系数上同调的同构，令 $u_n$ 为沿 $o$ 取完成系数的上同调映射。模 $p$ 的比较由 IsReductionMod.comp_algebraMap 给出。应用 FP.isBijective_of_isReductionMod 还需证明，若 $p$ 在 $\ker u_n$ 上满射，则 $X_n$ 有有限秩。选取 $X_n$ 中达到其秩的 $S$ 线性无关族 $(x_j)$。对各 $i$，在 $\ker u_n$ 上取到 $X_n$ 的坐标映射 $(\lambda_i\otimes1)t_n^{-1}$。若 $p$ 在核上满射，每个坐标值都是同一映射的另一个值的 $p$ 倍。$S$ 和 $X_n$ 都导出完备，后者由 IsDerivedComplete.cohomology 得到。以零映射 $S\to X_n$ 作近似，IsDerivedComplete.exists_eq_of_approx 给出坐标映射为零。若 $u_n(t_n(1\otimes x_j))$ 间有以 $a_j$ 为系数的有限 $A$ 线性关系，则对应的和在 $\ker u_n$ 中。取第 $i$ 个坐标得 $\sum_j\lambda_i(a_j)x_j=0$。线性无关性给出每个 $\lambda_i(a_j)=0$，由坐标分离得所有 $a_j=0$。该族在完成系数上同调中仍线性无关。经 linearIndependent_one_tmul 和 $\theta_n$ 得到目标中的 $B$ 线性无关族。目标为有限模，故这一族有限。 [导出完备性下的逐次逼近](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l35-isderivedcompleteexists_eq_of_approx) · [完备基变换的双射判据](/proof/notes?file=src%2FLib%2FPadicComparison%2FCompletion%2FRootSystems.lean#l173-fpisbijective_of_isreductionmod)

于是 $u_n$ 双射，$t_n$、$u_n$ 张量 $B$ 后与 $\theta_n$ 复合，得到 $B\otimes_S X_n$ 到目标周期上同调的同构。对每个 $x\in X_n$，展开各映射，用 crysComparison.pull_push 及伴随的三角恒等式，$1\otimes x$ 的像正是 crysComparison 沿 toCrysPoints 拉回的 $x$。纯张量 $b\otimes x=b(1\otimes x)$ 张成源，故拉回的像张成目标。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystalline%2FCrystallineClasses.lean&view=source&end=170#L124)
