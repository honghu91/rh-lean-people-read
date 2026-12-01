# PEL 一阶变形的切空间维数上界

### L19 类型类实例 L19

$\operatorname{Hom}_k(M,C)$ 由值域 $C$ 的乘法带有 $C$ 模结构。沿用平凡平方零扩张的交换环结构，$(a,f)(b,g)=(ab,ag+bf)$。交换性与结合性由 $C$ 的交换环律和模公理给出。 [Lean 源码](/?file=src%2FLib%2FShimura%2FDeformation%2FTangentBound.lean&view=source#L19)

### L21 类型类实例 L21

由 isUnit_iff_isUnit_fst，平方零扩张中的非单位恰为首坐标等于零的元素，因为 $k$ 是域。它们对加法封闭，应用 IsLocalRing.of_nonunits_add。 [Lean 源码](/?file=src%2FLib%2FShimura%2FDeformation%2FTangentBound.lean&view=source&end=22#L21)

### L31 sqZeroMap

将 $(a,f)$ 送到 $(\phi(a),\phi\circ f)$。逐坐标保持零、单位和加法。乘法的第二坐标为 $ag+bf$，经 $\phi$ 变为 $\phi(a)(\phi\circ g)+\phi(b)(\phi\circ f)$，故也保持乘法。 [Lean 源码](/?file=src%2FLib%2FShimura%2FDeformation%2FTangentBound.lean&view=source&end=32#L31)

### L35 toSqZeroSpec

取第一投影 $C\oplus\operatorname{Hom}_k(M,C)\to C$ 的谱映射。它与结构映射相容，因为先把 $k\oplus M^\ast$ 延拓到 $C\oplus\operatorname{Hom}_k(M,C)$ 再取首坐标，等于先取首坐标 $k$ 再延拓到 $C$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FDeformation%2FTangentBound.lean&view=source&end=36#L35)

### L38 exists_point_lift

在 $y$ 的闭点像附近用 exists_isEtaleChart 取 $x$ 的光滑群概形的 étale 坐标图。由于 $C$ 为局部环，整张 $\operatorname{Spec}C$ 都落在该图中。将坐标经 $C\to C\oplus\operatorname{Hom}_k(M,C)$ 的首分量嵌入提升。第一投影将坐标还原，étale 图的平方零提升性质遂给出点 $Z$，其约化正是基变换识别下的 $y$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FDeformation%2FTangentBound.lean&view=source&end=42#L38)

### L46 sqZeroSpecMap

对 sqZeroMap $\phi$ 取谱。与底 $\operatorname{Spec}(k\oplus M^\ast)$ 的结构映射相容，因为复合两个 sqZeroMap 就是对应代数映射复合后的 sqZeroMap。 [Lean 源码](/?file=src%2FLib%2FShimura%2FDeformation%2FTangentBound.lean&view=source&end=47#L46)

### L49 sqZeroSpecMap_point_lift

平方零扩张的映射与第一投影交换，因为两种复合在 $(a,f)$ 上都取 $\phi(a)$。对这张交换方块取谱，再由基变换点识别 pointEquiv 的定义及 $Z$ 的约化等式，得到所述提升等式。 [Lean 源码](/?file=src%2FLib%2FShimura%2FDeformation%2FTangentBound.lean&view=source&end=52#L49)

### L54 isInfinitesimal_of_comp_eq_zero

沿第一投影的谱映射限制 $Z$。所给复合等于零，经 eq_zero_iff_factors_zero_section 等价于限制后经零截面分解，这正是 IsInfinitesimal。 [Lean 源码](/?file=src%2FLib%2FShimura%2FDeformation%2FTangentBound.lean&view=source&end=56#L54)

### L60 tangent_bound

令 $\mathfrak p=\ker x_0.\mathrm{baseHom}$。好约化条件给出 $0\ne c\in\mathfrak p$、$t\equiv1\bmod\mathfrak p$ 且 $t\mathfrak p\subseteq(c)$，以及 $b\in\mathbb Z$ 使 $\beta-b\in\mathfrak p$、$\beta-b$ 与 $a=\bar\beta-b$ 互素。层级条件是 $\mathfrak N+\mathfrak p(\operatorname{char}k,a)=\mathcal O_E$。取无穷小点的对数 $\omega$。它可加、与底变换相容，在约化下为零，把 $u\in\mathcal O_E$ 的作用化为 $x_0.\mathrm{baseHom}(u)$ 的数乘，且 $\omega(W)=0$ 蕴含 $aW=0$。 [无穷小点的对数](/proof/notes?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean#l274-thetaobjectexists_tangent_log)

对局部 $k$ 代数 $C$ 上的 $\mathfrak p$-挠点 $y$ 取提升 $Y_y$，则 $cY_y$ 无穷小。任意两个提升的差无穷小，且乘 $c$ 后的对数为零，因为 $c$ 在 $k$ 中的像为零。故 $F_C(y)=\operatorname{snd}\omega(cY_y)\in\operatorname{Hom}_k(M,C)$ 与提升无关。用 $Y_y+Y_z$ 和 $uY_y$ 作为和与标量作用的提升，得到线性性。用 sqZeroSpecMap_point_lift 和对数的自然性得到在 $C$ 中的自然性。对于 $k[\varepsilon]$ 上约化为零的切向点，从其提升减去该提升沿约化再嵌入诱导的常值部分。差仍提升原来的切向点，且沿 $k[\varepsilon]\to k$ 诱导的进一步平方零约化为零，所以乘 $c$ 后的对数为零。由维数引理及给定的完整层级结构和特殊纤维，只须证明这些 $F_C(y)$ 在有限局部代数上分离 $M$。 [由扭点族推出维数界](/proof/notes?file=src%2FLib%2FShimura%2FDeformation%2FDrinfeldLifting.lean#l34-finrank_le_of_placetorsion)

设 $l\in M$ 被所有这些线性形式消灭。沿 $(u,\lambda)\mapsto u+\varepsilon\lambda(l)$ 拉回 $x$ 得 $z$，并令 $z_0$ 为 $x_0$ 的常值变形。二者都约化到 $x_0$。由 AgreeModEps.ringChar_smul_and_smul_eq_zero 和 Drinfeld 提升，将乘 $ac$ 提升为从 $z_0$ 到 $z$ 的群概形同态 $G$。为证其杀掉乘 $c$ 的核，取有限局部 $k[\varepsilon]$ 代数上的核点 $y$，借 $z_0$ 的基变换视为 $x_0$ 上的点 $v$，则 $cv=0$。由 L38 对 $v$ 取一般提升 $Y_v$，再沿该代数上的求值映射拉回得到 $z$ 的点 $y'$。求值与第一投影模 $\varepsilon$ 相同，故 $y'$ 与 $y$ 同余，Drinfeld 提升给出 $G(y)=ac y'$。因 $t\mathfrak p\subseteq(c)$，$tv$ 是 $\mathfrak p$-挠点。用 $tY_v$ 作其提升，并用 $t\equiv1\bmod\mathfrak p$，得 $\operatorname{snd}\omega(cY_v)(l)=F_C(tv)(l)=0$。首分量也为零，因此自然性给出 $cy'$ 的对数为零，于是 $ac y'=0$。应用除去同源映射的引理将 $G$ 通过乘 $c$ 分解，得到约化为乘 $a$ 的 $f:z_0\to z$。 [Drinfeld 提升](/proof/notes?file=src%2FLib%2FShimura%2FDeformation%2FDrinfeldLifting.lean#l171-drinfeld_lift) · [通过同源映射分解提升](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FLiftedIsogenies.lean#l192-exists_lift_of_kills_ker)

互素关系在 $k$ 中说明 $a\ne0$。对用于 exists_lift_of_kills_ker 的点，若 $f(y)=0$ 且 $a^2y=0$，则 $(\beta-b)ay$ 被特征数杀掉。伴随配对公式和 isLinear_and_pairing_eq_of_reduction 把它与任意点的配对化成含有 $f(y)$ 的配对，所以为零。刚性推出 $(\beta-b)ay=0$，再用 Bézout 等式得 $ay=0$。由此将 $a\,\mathrm{id}$ 经过 $f$ 分解得到约化为恒等的 $z\to z_0$。再分解一次恒等，得到同样约化为恒等的 $\nu:z_0\to z$。它保线性结构和配对。层级点的差 $z_0.\mathrm{levelPoints}(i)\,\nu-z.\mathrm{levelPoints}(i)$ 被 $\mathfrak N$ 杀掉，且约化为零，又由 AgreeModEps 被 $\mathfrak p(\operatorname{char}k,a)$ 杀掉，故层级条件使差为零。底环结构也相同，由刚性 hr.eq_of_hom 得 $z=z_0$，所给常值判据遂推出 $l=0$。应用上述维数引理，得到 $\operatorname{finrank}_k M\le |D.\mathrm{Index}|-1$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FDeformation%2FTangentBound.lean&view=source&end=128#L60)
