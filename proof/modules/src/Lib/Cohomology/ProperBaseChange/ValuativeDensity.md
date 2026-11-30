# 赋值地点、位移正合列、倾斜与上同调稠密性

### L42 IsProperOver

给定 $s\colon Z\to h_D$。要求每一对 $Z(C)$ 中的点的相等条件由 $C$ 的一个理想刻画，沿 $f\colon C\to C'$ 两点相等当且仅当 $f$ 杀死该理想。另要求有一个共同的源环 $T$ 及点 $a\in Z(T)$。每个代数闭域 $K$ 上的点 $z$，若其 $D$-结构映射的像落在赋值子环 $O$ 中，就来自将 $a$ 沿某个 $T\to O\hookrightarrow K$ 送出的结果。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=45#L42)

### L47 IsProperOver.ext_of_jointly_injective

取刻画 $x,y$ 重合的理想 $I$。各个 $\pi_j$ 下两点相等，故对任意 $t\in I$，所有 $\pi_j(t)$ 均为零。联合单射性给 $t=0$，于是 $I=0$。对恒等映射应用同一重合判据得到 $x=y$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=49#L47)

### L51 IsProperOver.injective_map_valuationSubring

将 $U\hookrightarrow F$ 看作常值的联合单射映射族，因为赋值子环的包含单射。L47 说明它诱导的点映射单射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=53#L51)

### L57 ResiduePlace

一个剩余赋值地点由 $P$ 的素理想 $q$、$\kappa(q)$ 的一个赋值子环 $O$ 及从 $D$ 出发的每个元素在 $\kappa(q)$ 中的像落在 $O$ 内的证明组成。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=60#L57)

### L66 ResiduePlace.prodValRing

对所有剩余赋值地点取其赋值子环的乘积，环运算逐坐标定义。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source#L66)

### L72 ResiduePlace.projRing

取乘积在给定地点 $j$ 的求值环同态。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source#L72)

### L75 ResiduePlace.PlaceField

取地点对应的素理想的剩余域 $\kappa(q)$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source#L75)

### L78 ResiduePlace.toFieldProd

在每个因子使用 $O_j\hookrightarrow\kappa(q_j)$，合为乘积环同态。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source#L78)

### L82 ResiduePlace.denominator

记 $t$ 在该剩余域的像为 $\bar t$。若 $\bar t\in O_j$，取分母 $b_j(t)=1$。否则由赋值子环的全性，$\bar t^{-1}\in O_j$，取它为分母。后一情形中 $\bar t$ 非零，因为零属于 $O_j$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=83#L82)

### L87 ResiduePlace.numerator

取 $a_j(t)=\bar t\,b_j(t)$。在 $\bar t\in O_j$ 时它是 $\bar t$，另一情形它是 $1$，两者都属于 $O_j$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=88#L87)

### L90 ResiduePlace.isCoprime_denominator_numerator

逐坐标有 $(1-a_j)b_j+a_j=1$，因为每个地点上至少有 $a_j,b_j$ 中一个为 $1$。这些等式组成乘积环的 Bézout 关系，经 $f$ 映射后仍是关系，故两像互素。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=91#L90)

### L95 ResiduePlace.fractionGraph

在 $\prod_j\kappa(q_j)\times C$ 中，先取由 $r\mapsto(r,f(r))$ 得到的底代数的像，再对第一坐标可乘入的底环元素且其 $C$ 坐标可逆的分母取饱和。所得子环由存在 $a,b\in\prod_j O_j$、$f(b)$ 可逆且 $a=bv$、$f(a)=f(b)c$ 的 $(v,c)$ 组成。沿 $(t,c)\mapsto((\bar t_j)_j,c)$ 取逆像，得到 $P\times C$ 中的子环。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=98#L95)

### L103 ResiduePlace.ValuativeLift

数据给出赋值子环乘积上的点，其到剩余域乘积的像与 $\xi$ 的像相同，并给定 $s$ 的 IsProperOver 证明。还要求每个 $a\in P$ 有 $y$ 使 $ya^2=a$，以及每个素剩余域代数闭。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=108#L103)

### L112 ResiduePlace.mem_fractionGraph

设图中有见证 $a,b$，满足 $a=\bar t b$ 且 $f(a)=f(b)c$，其中 $f(b)$ 可逆。由 $a_t=\bar t b_t$ 得 $a b_t=b a_t$，施 $f$ 后消去 $f(b)$ 即得 $f(a_t)=f(b_t)c$。反过来，若此等式成立，则 $f(b_t)$ 整除与它互素的 $f(a_t)$，故可逆。取 $a_t,b_t$ 作见证，满足饱和定义的全部条件。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=116#L112)

### L120 ResiduePlace.placeSpace

在对象 $C$ 上取从赋值环乘积到 $C$ 的环同态，按给出同一个 $Z(C)$ 点且对所有 $t$ 满足交叉乘积等式取商。对固定 $t$，分子、分母经每个映射后生成单位理想。若两组坐标的交叉乘积相等，用一组的 Bézout 关系可将另一组写成它的共同倍数，再用另一组的 Bézout 关系得该倍数可逆。因此此关系自反、对称且可传递。后复合环映射保持 $Z$ 的像与乘积等式，所以得到商上的映射，恒等与复合从代表元继承。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=123#L120)

### L127 ResiduePlace.placeSpaceMap

将 $f$ 的类送到 $Z(f)(z)$。等价关系的第一项保证与代表元无关，沿环映射后复合时由 $Z$ 的函子律得自然性。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=128#L127)

### L132 ResiduePlace.exists_factor_residueField

取 $q=\ker g$，它是素理想。先将 $g$ 降到 $P/q$，该整环中非零元素都映到域 $F$ 的非零元，因而映为单位。由剩余域的局部化泛性质得到 $\kappa(q)\to F$ 及所需分解等式。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=134#L132)

### L138 ResiduePlace.placeGraph

选代表元 $f$ 并取其 fractionGraph。等价代表元给出的每对分子、分母相差一个共同单位因子，见 L120，因此 L112 的等式对两组坐标等价。所得子环随代表元不变。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=139#L138)

### L141 ResiduePlace.placeGraph_map

在代表元 $f$ 上用 L112。环映射 $k$ 将等式 $f(a_t)=f(b_t)c$ 送到 $(kf)(a_t)=(kf)(b_t)k(c)$，后者正是后复合代表元的图条件。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=142#L141)

### L148 ResiduePlace.killingPlaces

保留使每个 $t\in I$ 都具有图值 $0$ 的地点。环映射保持零，L141 使这一条件后复合后仍成立，故得到子函子。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=149#L148)

### L153 ResiduePlace.finiteSubring

取 placeGraph 经第一坐标投到 $P$、再映入 $\kappa(q)$ 的像子环。其元素就是在 $y$ 处有有限值的 $P$ 元素的剩余类。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=154#L153)

### L158 ResiduePlace.placesFiniteOn

在杀死 $q$ 的地点中，同时要求结构映射杀死 $J$，并要求 $B$ 包含于该地点的有限值子环。后一个条件沿箭头保持，因为 L141 将同一个 $t$ 的见证图值送到目标图中。前一个条件由环映射保持零，所以可以取两子函子的交。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=159#L158)

### L163 ResiduePlace.placeGraph_unique

取代表元 $f$。若 $c,d$ 都是图值，则 L112 给 $f(b_t)(c-d)=0$。有图值时 $f(b_t)$ 由 L90 及 $f(a_t)=f(b_t)c$ 可逆，故 $c=d$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=165#L163)

### L167 ResiduePlace.isRelAffine_killingPlaces

固定由 $f$ 代表的地点。沿任意后续环映射，$t$ 的图值为零等价于 $f(a_t)$ 的像为零，见 L112。故杀死 $I$ 的条件由所有 $t\in I$ 的这些元素的零点条件刻画，单位条件集合取空。isRelAffine_of_zero_unit_locus 给出相对仿射性。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=169#L167)

### L171 ResiduePlace.mem_finiteSubring_iff

若 $\bar t$ 来自一个有图值 $c$ 的 $u\in P$，则 $t-u\in q$。地点杀死 $q$，故图中有 $(t-u,0)$，与 $(u,c)$ 相加得 $(t,c)$。由 L112、L90 可知 $f(b_t)$ 可逆。反向若该分母可逆，令 $c=f(b_t)^{-1}f(a_t)$，则 $(t,c)$ 在图中，因此 $\bar t$ 属于有限值子环。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=174#L171)

### L176 ResiduePlace.mem_fractionGraph_projRing

在第 $j$ 坐标，$\bar t\in O_j$ 时分母为 $1$、分子等于 $\bar t$。沿 $\phi$ 送出，L112 给所述图值。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=177#L176)

### L179 ResiduePlace.projRing_mem_killingPlaces

若 $t$ 属于地点的素理想，该坐标的剩余类为零，分子为零。沿投影及 $\phi$ 应用 L112，图值为零。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=181#L179)

### L183 ResiduePlace.isRelAffine_placesFiniteOn

在杀死 $q$ 的一个点处选代表元 $f$。对后续环映射，结构映射杀死 $J$ 可用 $J$ 的元素的结构像为零来刻画。由于 $q$ 极大，$P\to\kappa(q)$ 满射，故可逐一用 $P$ 中剩余类在 $B$ 内的 $t$ 检查有限值性；按 L171，这正是相应 $f(b_t)$ 的像可逆。两组条件是零点和单位条件，由 isRelAffine_of_zero_unit_locus 得结论。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=187#L183)

### L189 ResiduePlace.baseRingMap_mem_placeGraph

取代表元 $f$，在饱和条件中选分母 $1$，分子选 $z$ 的结构映射在 $d$ 上的值。由 z.map_point_eq，这个分子在各 $\kappa(q_j)$ 的像等于 $\xi$ 的结构映射在 $d$ 上的剩余像。分子经 $f$ 的像又由结构映射自然性等于 $x$ 的结构值，故给出图中的一对。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=191#L189)

### L196 ResiduePlace.exists_place_of_isLocalRing

用 $f\colon\prod_j O_j\to R$ 表示 $x$，取 $R$ 的极大理想在乘积环中的逆像 $\mathfrak p$。该乘积是测试环，由 IsTest.exists_valuationSubring_atPrime，可把其在 $\mathfrak p$ 的局部化实现为某代数闭域 $K$ 的赋值子环 $U$。$f$ 经过 $U$ 分解为 $\psi\colon U\to R$；$\mathfrak p$ 在 $U$ 的扩张是极大理想，其像落入 $R$ 的极大理想，故 $\psi$ 是局部同态。
 
乘积中逐坐标非零的元素经局部化映到 $K$ 的单位。因此按局部化泛性质，$\prod_j O_j\to U\hookrightarrow K$ 延拓为 $G\colon\prod_j\kappa(q_j)\to K$。将 $P\to\prod_j\kappa(q_j)\to K$ 用 L132 分解为 $P\to\kappa(q)\xrightarrow{\lambda}K$。取 $V=\lambda^{-1}(U)$，它是 $\kappa(q)$ 的赋值子环。$z$ 与 $\xi$ 在剩余域乘积上相同，故 $D$ 的像在 $V$。$\lambda$ 限制到 $V$ 后接 $\psi$ 给局部同态 $\phi\colon V\to R$，因为在 $U$ 可逆的 $\lambda(v)$ 的逆仍来自 $V$，而 $\psi$ 反映单位。
 
对任意同一素点下含基底像的 $O\subseteq V$，比较原乘积到 $U$ 的映射与经第 $(q,O)$ 投影、再沿 $\lambda$ 到 $U$ 的映射。两者的 $Z$ 点在 $K$ 中由 z.map_point_eq 及同一个 $P\to K$ 相等，由 L51 在 $U$ 中也相等。每个 $t$ 的两组分子、分母在 $K$ 中都满足分子等于同一个 $\lambda(\bar t)$ 乘分母，所以交叉乘积相等，且可降回 $U$。它们因此定义同一地点，沿 $\psi$ 后复合就得到所需的 $R$ 上的表示。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=217#L196)

### L219 ResiduePlace.isProperOver_placeSpace

两个地点用 $f,g$ 表示。取 $Z(f)(z),Z(g)(z)$ 的重合理想，并加上每个 $t$ 的交叉乘积之差生成的理想。对任意后续环映射，该和理想被杀死正好等价于两组地点数据全部相等，给出闭对角线条件。
 
共同的源点取赋值环乘积上恒等映射的类。设 $x$ 是代数闭域 $K$ 上的地点，其基底像落在 $K$ 的赋值子环 $O$。由 L196 可用一个剩余赋值子环 $V$ 及局部同态 $\phi\colon V\to K$ 表示。取 $V'=\phi^{-1}(O)\subseteq V$；它也是同一剩余域的赋值子环。确实，对 $t\in V$，若 $\phi(t)\notin O$，则 $\phi(t)\ne0$，局部性使 $t$ 在 $V$ 可逆，而 $\phi(t^{-1})\in O$；若 $t\notin V$，先对 $t^{-1}\in V$ 用同一判据。由 L189、L176 和图值唯一性，$D$ 的像在 $V$ 下映到 $x$ 的结构值，故落在 $V'$。沿乘积投影到 $V'$ 再沿 $\phi$ 取值于 $O$，送到 $K$ 后按 L196 给回 $x$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=229#L219)

### L231 ResiduePlace.finiteSubring_total_and_exists_place

由 L196 取 $x$ 的局部表示 $(p,V,\phi)$。它由 L179 杀死 $p$，题设还使它杀死 $q$。若 $t\in q$，取 $y$ 使 $yt^2=t$，于是 $(1-yt)t=0$。若 $t\notin p$，则 $1-yt\in p$；又 $yt\in q$。将两项的零图值相加，得到 $1$ 的图值为零，与图中已有的 $(1,1)$ 及 L163 矛盾。因此 $q\subseteq p$，因 $q$ 极大而 $q=p$。
 
由 L171，$\bar t$ 在有限值子环当且仅当其分母经 $\phi$ 可逆。若 $\bar t\in V$，分母为 $1$；若 $\bar t\notin V$，分母 $\bar t^{-1}$ 在 $V$ 中非单位，且由局部性在 $R$ 中仍非单位。借 $P\to\kappa(q)$ 的满射，有限值子环恰等于 $V$。第一结论因此由赋值全性给出；对任意包含于它的赋值子环 $O$，L196 给要求的投影分解。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=240#L231)

### L253 TimesBNat

取 $C$ 和单对象范畴 $B\mathbb N$ 的积；后者的态射由自然数标记，合成为相加。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source#L253)

### L256 TimesBNat.fst

对象和态射都取积范畴的第一坐标。积范畴逐坐标复合，故这是函子。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source#L256)

### L259 TimesBNat.incl

将 $A$ 送到 $(A,*)$ 且将 $f$ 送到 $(f,\mathrm{id}_*)$。恒等和复合直接由积范畴的定义保持。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source#L259)

### L267 TimesBNat.natWithShift

先投影到 $B\mathbb N$，再取唯一对象的协 Yoneda 函子并作宇宙提升。值是自然数集合，第二坐标的态射 $k$ 使数值加上 $k$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source#L267)

### L271 TimesBNat.shiftEnd

令 $k$ 作用为 $Y(\mathrm{id}_A,k)$。它与 $C$ 的箭头作用交换，因为在积范畴中两个坐标的箭头交换；零作用为恒等，$k+l$ 的作用为两次作用的复合，故得到到自然端同态的加法特征。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=272#L271)

### L276 IsLine

把 IsLine 定义为沿比较 $a$ 的自由阿贝尔化拉回在每个 Ext 次数上双射，系数沿第一投影限制。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source#L276)

### L281 TimesBNat.isBijective_induced

用 HasUnivPoints.isBijective。对 $A$ 处的 $x\in X(A)$ 取 $(A,*)$ 处的 $(x,0)$，底层箭头为恒等。给定兼容目标 $(X(f)x,k)$，唯一的提升箭头是 $(f,k)$，因为它把零平移到 $k$。底层系数映射是恒等，满足泛点的双射条件。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=283#L281)

### L286 TimesBNat.shortExact_induced

在 $A$ 上记 $\gamma=Y(\mathrm{id},1)$。第一箭头在生成元上为 $d[x,k]=[\gamma x,k]-[x,k+1]$，第二箭头为 $e[x,k]=[\gamma^k x]$。因此 $ed=0$；第二箭头自然，因为任一态射的第二坐标同时造成次数平移和 $Y$ 的相应作用，而第一坐标与这些作用交换。
 
逐对象取 $e$ 的截面 $s[x]=[x,0]$。定义 $d$ 的左逆 $r$，在生成元上取 $r[x,0]=0$，并递推 $r[x,k+1]=r[\gamma x,k]-[x,k]$，再线性延拓。递推给 $rd=\mathrm{id}$，且 $es=\mathrm{id}$。对 $k$ 归纳，$dr[x,k]=[x,k]-[\gamma^k x,0]$，故 $dr+se=\mathrm{id}$。每个对象的序列分裂正合，逐点判据给函子短正合列。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=299#L286)

### L302 KoszulExact

要求 $i$ 单射、$g$ 的每个固定点属于 $i$ 的像，并且差映射 $z\mapsto g(z)-z$ 满射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=303#L302)

### L308 IsLine.of_acyclic

记 $L$ 为 L286 中由限制到 $C$ 后的 $Y$ 与自然数位移所诱导的项。从题中的 $e$、无环比较 $a$ 和 L281，得到 $L$ 上零次上同调由 $F'(E)$ 双射参数化，正次上同调为零；记零次识别为 $r$。在生成元上检查两式。沿 L286 的差箭头前复合对应 $r(z)\mapsto r(F'(g)z-z)$，由 $hg$ 的交换式。沿 L286 的增广前复合，把由 $y\in F'(\psi A)$ 经 $q$ 给出的类送到 $r(F'(i)y)$，由 $hi$ 及 $q$ 自然性。
 
若两个 $y$ 给出相同的零次类，上述增广式、$r$ 及 $F'(i)$ 的单射给出它们相等。任意 $Y$ 上的零次类沿增广拉回后为 $r(z)$，再沿差箭头拉回为零，故 $F'(g)z=z$。KoszulExact 给 $z=F'(i)y$，而增广满射，故此 $y$ 给回原类。对正次，反变长正合列中 $Y$ 上的类注入 $L$ 上的类，因为前一次的差映射满射：次数零由 KoszulExact 中的 $F'(g)-1$ 满射，正次数因两项为零。于是 $Y$ 的正次也为零。最后应用 isBijective_reprBy_iff。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=327#L308)

### L338 homTiltIso

正向自然变换将 $b\to S^\flat$ 施 Witt 函子，再沿 $A_{\inf}\to O_C$ 换底，并用 thetaIso 识别所得目标为 $S$。验证逐点双射时，用换底伴随把右端的一条箭头写成相容的 $g\colon W(b)\to S$。记 $[x]$ 为 Teichmüller 提升。$g$ 模 $p$ 后经常数坐标 $W(b)\to b$ 分解，因为此坐标满射且核是 $(p)$，见 witt_reduction_spec。得到 $\varphi\colon b\to S/p$，它在 $x$ 上取 $g([x])\bmod p$。
 
由 $b$ 完美，用 Perfection.lift 将 $\varphi$ 唯一提升为 $\psi\colon b\to S^\flat$，第 $n$ 坐标由 $\varphi(x^{p^{-n}})$ 给出。由于 $g$ 与 $A_{\inf}$ 结构相容，在 $O^\flat$ 的 Teichmüller 提升上取模 $p$ 便得到相同的零坐标。完美化的坐标外延性因此给 $\psi$ 的 $O^\flat$-线性结构相容。对每个 $x$，序列 $g([x^{p^{-n}}])$ 的 $p$ 次幂逐项兼容，模 $p$ 给 $\psi(x)$ 的各坐标；teichmuller_spec 遂给 $\psi(x)^\sharp=g([x])$。由 thetaIso 的纯张量公式及 witt_hom_ext，两个到 $S$ 的 Witt 向量映射相同，故 $\psi$ 确为原像。若另一个提升给同一个 $g$，用同一纯张量公式模 $p$ 得它的零坐标也为 $\varphi$，由完美化泛性质即等于 $\psi$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=354#L338)

### L357 类型类实例 L357

给定两个测试对象的倾斜之间的代数同态，用 Witt 向量、换底及两个 thetaIso 分量构造原测试的箭头。thetaIso 的自然性说明其倾斜与给定同态在 L338 的同构下有相同的像，L338 的单射性给出两者相等，故倾斜函子满。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=358#L357)

### L360 类型类实例 L360

底环上的代数同态相等时，原测试范畴态射相等，因为态射由其代数同态分量确定。这给忘至代数的函子以忠实性。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source#L360)

### L362 类型类实例 L362

thetaIso 将倾斜、Witt 向量与换底的复合识别为 L360 的忠实函子。若两个箭头的倾斜相等，则复合后的像相等，借自然同构与忠实性可得原箭头相等。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source#L362)

### L376 PerfectAlg

取交换 $S$-代数中 $p$ 次幂映射双射的对象，构成满子范畴。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source#L376)

### L380 类型类实例 L380

对象 $b$ 的第二分量就是其底环的 PerfectRing 证明，直接用作实例。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source#L380)

### L383 MaxIdealFlat

取倾斜整数环 $O^\flat$ 的极大理想的元素类型，沿子模结构继承 $O^\flat$ 作用。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source#L383)

### L386 PadicTest.perfectTilt

沿通常的倾斜函子取测试对象的倾斜。每个倾斜的完美性由 isPerfectTorsionFree_tilt 的第一项给出，故提升到 L376 的满子范畴。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=387#L386)

### L389 p_eq_zero_of_algebra_oFlat

将 $O^\flat$ 中的 $p=0$ 沿代数结构映射送到 $S$。环同态保持自然数的像，故 $p$ 在 $S$ 中也为零。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=390#L389)

### L394 perfectRing_monoidAlgebra

在单项式上，Frobenius 给系数取 $p$ 次幂，并把指标乘 $p$。该式在整个幺半群代数上成立，由特征 $p$ 的 Frobenius 环同态性和单项式的生成性质。系数变换是 $O^\flat$ 上的 Frobenius 等价，指标变换由非负有理数的非零标量 $p$ 给加法等价，逆变换乘 $1/p$。二者诱导的代数环等价的复合即是 Frobenius，故其双射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=397#L394)

### L399 isReduced_of_perfectRing

由 $p>1$，isReduced_iff_pow_one_lt 将约化性归结为 $x^p=0$ 蕴含 $x=0$。完美性的单射部分将 $x^p=0^p$ 消去，得到结论。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=400#L399)

### L404 laurent_split

对 Laurent 单项式按整数指数分两类。非负指数属于 $P(T)$ 部分，指数为 $-(n+1)$ 的单项式属于 $T^{-1}Q(T^{-1})$ 部分。按有限和相加，得到每个 Laurent 多项式的分解。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=406#L404)

### L411 natCast_eq_zero_of_algebra

$S\to B$ 保持自然数的像，把已知的 $(p:S)=0$ 送过去。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source#L411)

### L413 PerfectAlg.closed_under_widePushoutShape

把 $S$-代数看成交换环范畴中 $S$ 之下的对象。底环忘却函子保持这种宽推出。给定底环图表的余锥，沿共同源对象把 $S$ 映到余锥顶点，各箭头的交换性保证所有余锥腿都是 $S$-代数同态，因此宽推出的泛性质也在 $S$-代数中成立。由 L411，图表底环中有 $p=0$，$p$ 次幂给出底环函子上的自然变换。它在每个完美图表对象上是同构，因此由 isIso_app_coconePt_of_preservesColimit，它在宽推出的底环上也是同构。这就给出宽推出代数的完美性。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=419#L413)

### L424 exists_perfection_quotient

令 $Q=B/(t)$。若 $Q$ 平凡，直接以 $Q$ 和商映射为见证；泛性质由商环给出，且 $t$ 整除任意差，所有目标元已经在像中。若 $Q$ 非平凡，用 L411 得特征 $p$，取 PerfectClosure $Q$ 并以商映射后接其典范映射为 $e$，结构映射也由此复合给出。任意送 $t$ 为零的代数映射先过 $Q$，再由 PerfectClosure.lift 延到其完美闭包。完美闭包中两个原环元素同像，当且仅当某次迭代 Frobenius 后在 $Q$ 中相等，故在 $B$ 中得到 $t\mid r^{p^n}-s^{p^n}$。闭包中任意元素取某次迭代 $p$ 次幂落在 $Q$ 的像中，再沿商满射取代表元。最后，商映射本身杀死 $t$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=437#L424)

### L441 perfectRing_of_pow_surjective

用 $p=0$ 使 $p$ 次幂成为环同态。其核在约化环中为零，因为 $x^p=0$ 使 $x$ 幂零。因此它单射，题设给满射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=442#L441)

### L444 perfectRing_tensor

张量积是交换 $S$-代数中 $B,D$ 在 $S$ 上的推出。两个对象完美，初始 $S$-代数也因题设完美。应用 L413 的宽推出封闭性便得该张量积完美。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=446#L444)

### L451 exists_perfect_blowup_charts

用 L424 将 $B[X]/(f-gX)$、$B[X]/(g-fX)$ 和 $B[T,T^{-1}]/(f-gT)$ 各自完美化，记为 $B_1,B_2,B_0$。两个图表到交叠的映射分别代 $X=T,T^{-1}$，关系成立因 $f=gT$。从 $B$ 取常数映射 $i_1,i_2$，它们满足各自整除式。令 $j(y,z)=j_1(y)-j_2(z)$。
 
给定 $B_0$ 中的元素，L424 使它的某个 $p^n$ 次幂来自 Laurent 多项式。用 L404 把该多项式写成两侧图表多项式的和，在完美环 $B_1,B_2$ 分别取相应 Frobenius 根，一侧加上负号。Frobenius 与各映射及加法相容，并在 $B_0$ 中单射，故所得在 $j$ 下回到该元素。
 
若 $j(y,z)=0$，先取同一 Frobenius 次数，使 $y,z$ 的幂分别由两个图表的多项式 $P,Q$ 给出。由 L424 的核判据，再施一次迭代 Frobenius，使 $P(T)-Q(T^{-1})$ 成为 $(f-gT)$ 的 Laurent 倍数，其中 $P,Q$ 现指取幂后的式子。将倍数分成 $U(T)+T^{-1}V(T^{-1})$，从两侧分别减去 $(f-gT)U(T)$ 和 $(g-fT^{-1})V(T^{-1})$ 后，两侧在 Laurent 环中相等。左式只有非负次数，右式只有非正次数，故由 eq_C_of_toLaurent_eq 两者等于同一常数。由于 $B$ 完美，取该常数的相应 Frobenius 根，再用两个图表中 Frobenius 的单射性，得到 $(y,z)$ 来自 $B$。来自 $B$ 的两像在交叠一致，故正合。
 
最后任取完美 $S$-代数 $D$。由 L444、L399，$B\otimes_S D$ 约化。若 $x$ 在张量后的两图表中都为零，只需在其每个素剩余域中检验 $x$ 的像。该域中 $f,g$ 两像有一个整除另一个，选满足相应关系的 $X$ 值。必要的完美目标取该剩余域的完美闭包，原域到它单射，由 L424 的零理想情形和域的约化性可见。用图表的泛性质将取值映射过相应图表，再与 $D$ 的映射组成张量积上的映射。按纯张量核对，它把 $x$ 送为原来的剩余像在完美闭包中的像。这个像为零，故原剩余像为零。遍历所有素理想，约化性给 $x=0$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=479#L451)

### L486 类型类实例 L486

将 $A_{\inf}=W(O^\flat)\to O^\flat$ 的零坐标同态与 $O^\flat\to b$ 复合，给 $b$ 以 $A_{\inf}$-代数结构。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source#L486)

### L488 类型类实例 L488

L486 的标量作用由 $O^\flat$ 的标量作用经零坐标复合而成，因此复合代数结构的标量塔实例适用。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source#L488)

### L492 wittConstCoeff

Witt 零坐标保持环运算，且与 $A_{\inf}$ 的结构映射相容。先将其写为 $A_{\inf}$-代数同态，再取其底层线性映射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source#L492)

### L494 isSMulRegular_tensor_witt

由 $p^\flat$ 在 $O^\flat$ 中非单位以及 OFlat.exists_dvd_pow，任一非零元整除某个 $(p^\flat)^n$。所以 $b$ 上乘 $p^\flat$ 单射蕴含 $b$ 作为 $O^\flat$-模无挠，见 isTorsionFree_of_dvd_pow；在赋值环上该模因而平坦。witt_reduction_spec 应用于 $A_{\inf}$ 和 $W(b)$，给出两边的模 $p$ 约化，并给 $W(b)$ 上乘 $p$ 单射。将这些条件与 $\mathcal A$ 上乘 $p$ 单射代入 isSMulRegular_tensor_of_flat_mod，得张量积上乘 $p$ 单射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=498#L494)

### L504 tensorCoeff

将每个 $O^\flat$-代数视作其底层模，再右张量固定模 $M$。箭头作用为原代数同态在第一因子上的张量。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source#L504)

### L508 almostCoeff

在 L504 中取固定模为 $N\otimes_{O^\flat}\mathfrak m$，其中 $\mathfrak m$ 是 $O^\flat$ 的极大理想。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=509#L508)

### L513 MaxIdealFlat.exists_smul_eq

若 $m=0$，可取 $s=t,k=0$ 和 $n=1$。若 $m\ne0$，在绝对整闭的 $O^\flat$ 中取 $s$ 使 $s^2=m$。因为极大理想是素理想，$s$ 也在其中，因此可取 $k=s$。$s$ 是非单位，且 $t\ne0$，由 OFlat.exists_dvd_pow 有 $t\mid s^n$ 对某个 $n$ 成立。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=515#L513)

### L522 IsRelAffine.hasCohomDenseImage_of_lifts

固定测试环 $A$ 上的 $y\in Y(A)$，记 $U\subset h_A$ 为像子函子沿 $y$ 的逆像。需证 $U$ 的包含是上同调等价。满忠实的 testIncl 使测试范畴上以恒等点作出的可表比较及其对子函子的限制逐点双射，故可在环范畴的 $U\to h_A$ 上证明。
 
由相对仿射性，$X$ 在 $y$ 上的纤维可表。此纤维到 $h_A$ 的映射经 $U$ 分解，到 $U$ 的映射逐点满射，且由沿单射 $U\to h_A$ 换底仍相对仿射。故 $U$ 和 $h_A$ 都有连续上同调所需的相对仿射图表。对 $A$ 的理想 $J$，取 $h_A$ 中杀死 $J$ 的子函子。这些零点域相对仿射，按理想反序变化，由结构映射的核刻画；杀死 $1$ 只可能到零环。对幂等元 $e$，杀死 $e$ 或 $1-e$ 的两个域的并由 locConstCoeff 的幂等分割性质上同调稠密。因此可用 Components.isCohomEquiv_of_connected。
 
为检查其剩余条件，设 $J$ 真且对每个幂等元至少含 $e,1-e$ 中一个。选含 $J$ 的极大理想 $q$，将 $A_q$ 实现为代数闭域的赋值子环 $O$。若 $f\colon A\to B$ 杀死 $J$，任意 $b\notin q$ 都整除某个不在 $q$ 的幂等元 $e$，由测试环的 exists_idempotent_dvd_of_notMem。此时 $1-e\in J$，所以 $f(e)=1$，从而 $f(b)$ 可逆。故 $f$ 经 $O$ 分解。$y$ 在 $O$ 上有 $X$ 中的提升，由题设的赋值点满射；再沿 $O\to B$ 送出即知 $f$ 对应的点落在 $U$。所以在这个零点域上，$U$ 的包含逐点双射，满足连通分量判据，进而得到所需的上同调等价。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=540#L522)

### L545 IsCohomDense.of_affine_cover

固定 $y\in Y(A)$。对每个满足 $V_i$ 在测试环上包含于 $U$ 的指标 $i$，取 $V_i$ 沿 $y$ 的可表纤维 $h_{B_i}\to h_A$。把各 $A\to B_i$ 合成 $A\to\prod_i B_i$。在任一代数闭域的赋值子环上，题设使 $y$ 的像落入其中一个这样的 $V_i$，故相应 $A$-点从 $B_i$ 提升，再经乘积投影得到乘积环上的提升。L522 说明其像在 $h_A$ 上上同调稠密。
 
在该像中的测试点用 $g\colon\prod_i B_i\to C$ 表示。对任一 $C$ 的极大理想，有限乘积的坐标幂等元像之和为 $1$，故其中一个 $g(e_i)$ 在该极大理想外。沿任何反转它的箭头，幂等元成为 $1$，其余坐标被杀死，故该环映射过 $B_i$ 分解。此时对应点落入 $V_i$，因此落入 $U$。局部常值系数的 Zariski 下降给 $U$ 在前述像上的上同调稠密性，再用稠密性的传递及 $h_A$ 的恒等点，得到结论。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FValuativeDensity.lean&view=source&end=558#L545)
