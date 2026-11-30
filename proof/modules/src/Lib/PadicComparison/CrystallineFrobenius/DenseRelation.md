# Galois 转移与 Frobenius 关系的局部化

### L19 ellAdicCohom.transfer

设 $W,Y$ 在底环上固有，$c:W\to Y$ 是有限群 $\Delta$ 的 Galois 覆盖，群元 $a(g)$ 在 $W$ 上作用。将转移引理 `exists_transfer_map` 用于 $\Omega$-基变换后测试点的自由阿贝尔群函子，得到商 $Q$ 和映射 $m,l,\nu$。用通常复合顺序写，有 $lm=\mathbb Z[c]$、$\nu m=\sum_g\mathbb Z[a(g)]$ 及 $\mathbb Z[c]\nu=|\Delta|l$。要使 $l$ 诱导上同调同构，需验证像和成对点的两个稠密性条件。 [Galois 覆盖的定义](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FLocalTerms.lean#l99-isgaloiscovering) · [自由阿贝尔群函子上的转移](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FRelativeChains.lean#l89-exists_transfer_map)

对任意域值点，用覆盖满射性找同底的上方点，由固有态射的 `hasCohomDenseImage_of_surjective` 得到像的稠密性。对纤维积中的域值点 $(z_0,z_1)$，两点的 $\Omega$-结构相同，且该域特征为零。由覆盖的挠子条件，$z_1=a(d)z_0$。用 $g\mapsto gd$ 重排，有 $a(g)z_1=a(gd)z_0$。由 `isCohomDense_of_coincidences`，域值点上这些逐项重合的关系给出所需的成对子函子的上同调稠密性。先用有限系数得到 $l$ 的上同调等价，再由 `bijective_ellAdicPull` 知 $l^*$ 在所用有理 $\ell$-进上同调上是双射。 [满射的像在上同调意义下稠密](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FProperFunctors.lean#l49-isproperoverhascohomdenseimage_of_surjective) · [由域值点上的相等关系得到上同调稠密性](/proof/notes?file=src%2FLib%2FCohomology%2FProjectiveLine%2FNormalizationPullback.lean#l308-isproperoveriscohomdense_of_coincidences) · [转到有理 ℓ 进上同调上的双射](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FEllAdicCohomology.lean#l91-iscohomequivbijective_elladicpull)

定义 $N=|\Delta|^{-1}\nu^*$。由于有限群有恒等元，阶数非零，故可除。转移公式给 $Nc^*=l^*$，所以 $c^*$ 单射。若 $y$ 被每个群元固定，取 $x$ 使 $l^*x=Ny$。由余下的转移公式得到 $c^*x=m^*Ny=|\Delta|^{-1}\sum_g a(g)^*y=y$。因此每个不变类都在像中。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystallineFrobenius%2FDenseRelation.lean&view=source&end=37#L19)

### L44 exists_cancels_frobPow_locally

由 `exists_finiteType_atlas` 取一个仿射测试图 $\operatorname{Spec}T\to W$，使每个所论测试点都可提升到此图。由于 $R$ 诺特且该图有限型，$T$ 诺特。记 $\alpha=\mathfrak wT$，由 `exists_primeSpectrum_prod_le` 在 $T/\alpha$ 中取有限个素理想，使其乘积包含在零理想中。将它们拉回成 $T$ 中的 $\mathfrak q_l$，于是各 $\mathfrak q_l\supset\alpha$ 且 $\prod_l\mathfrak q_l\subset\alpha$。以这些理想的个数为 $M$。 [有限型测试图的存在性](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FProperSchemes.lean#l17-exists_finitetype_atlas)

给定 $z,j$ 与测试点 $x$，用图提升 $x$，得到 $T$ 到测试环的映射 $\beta$。它保持 $R$-结构。测试环由赋值环因子组成，记某因子上的像为 $z_i$ 和 $\beta_i$。假设保证 $\beta_i(\alpha)$ 中每个元素被 $z_i^{M+1}$ 整除。因 $p\in\mathfrak w$、因子中的 $p$ 非零，$z_i\ne0$。又 $p$ 是非单位且 $p\mid z_i^j$，所以 $z_i$ 是非单位。若每个 $\mathfrak q_l$ 都有一个 $r_l$ 使 $z_i\nmid\beta_i(r_l)$，赋值环的整除全序给 $\beta_i(r_l)\mid z_i$。其乘积于是整除 $z_i^M$，但 $\prod_l r_l\in\alpha$，故 $z_i^{M+1}\mid z_i^M$，与 $z_i$ 非零非单位矛盾。因此每个因子可选 $\tau(i)$，使 $\beta_i(\mathfrak q_{\tau(i)})\subset(z_i)$。

令 $b_l$ 为对应 $\tau(i)=l$ 的因子的示性幂等元。它们相加为 $1$，所以对任一极大理想 $m$，可取 $b=b_l\notin m$。对 $r\in\mathfrak q_l$，逐因子有 $z\mid b_l\beta(r)$。任一使 $b_l$ 成为单位且杀掉 $z$ 的取值 $\rho$ 遂杀掉 $\beta(\mathfrak q_l)$，所以 $\rho\beta$ 经 $T/\mathfrak q_l$ 分解。

在 $\mathfrak q_l$ 的剩余域上，$p=0$ 且 $\mathfrak w$ 被杀掉，故可用给定的 `CongruenceRelation`。各项是沿相应的 Frobenius 幂、仿射图及 $u_i$ 复合后的点。$T/\mathfrak q_l$ 单射入其分式域。由目标的固有性所给 `ext_of_jointly_injective`，域上相等的项在此整环上已经相等。所以域上系数相消的形式和在此整环上同样相消。再沿商环到 $D$ 的映射取值，Frobenius 与特征 $p$ 的环映射交换，得到所求的局部相消。 [Frobenius 同余关系的定义](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FLocalTerms.lean#l92-congruencerelation) · [由联合单射检验固有目标上的等式](/proof/notes?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean#l47-isproperoverext_of_jointly_injective) · [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FCrystallineFrobenius%2FDenseRelation.lean&view=source&end=81#L44)
