# Grothendieck 符号、变换律与乘积公式

### L22 jouanolouRel

取满足 $\ell\cdot\overline{f(v)}=1$ 的点对 $(v,\ell)$。对测试箭头，两因子的自然性及底环同态保持有限和、乘法和 $1$，故该关系在取像后仍成立。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FGrothendieckSymbol.lean&view=source&end=24#L22)

### L26 exists_jouanolouRel_of_unimodular

把生成单位理想的元组投影到底环，所得元组仍生成单位理想。由 mem_span_range_iff_exists_fun，将 $1$ 表为其坐标的线性组合，取系数向量为 $\ell$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FGrothendieckSymbol.lean&view=source&end=28#L26)

### L32 类型类实例 L32

Hodge 系数在此测试上是外代数的底层加群，取外代数原有的 $c.\mathrm{baseAlg}$-模作用。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FGrothendieckSymbol.lean&view=source#L32)

### L36 detCochain

把带 $d$ 个见证的自由生成元送到 $\det(\ell_i)\,\omega(v)$，再线性延拓到自由阿贝尔群。对测试间箭头，行列式与底环映射交换，$\omega$ 自然，外代数映射保持相应数乘，所以得到自然变换。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FGrothendieckSymbol.lean&view=source&end=38#L36)

### L40 sum_minor_eq_mul_det

由各行与 $f$ 的点积为 $1$，将矩阵的第 $i$ 列替换为全 $1$ 列。按第 $i$ 列作 Laplace 展开，得左侧的余子式和。另一方面，全 $1$ 列是原各列按 $f$ 的分量所作线性组合，除第 $i$ 列外的项都因为出现重复列而为零，由 det_updateCol_sum 得替换后的行列式为 $f_i\det t$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FGrothendieckSymbol.lean&view=source&end=43#L40)

### L47 detCocycle

对带 $d+1$ 个见证的生成元，边界交替删除一个见证。将这 $d+1$ 行补上一个首列全零的列，原各见证关系不变，对补列坐标取 $0$。在 sum_minor_eq_mul_det 中用首列，所得交替余子式和为 $0$。乘 $\omega(v)$ 后即 detCochain 作用在边界上的值。因此 detCochain 杀掉边界，由余核的泛性质下降为 detCocycle。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FGrothendieckSymbol.lean&view=source&end=50#L47)

### L52 pi_comp_detCocycle

detCocycle 由余核的泛性质定义，和商箭头复合按定义给回 detCochain。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FGrothendieckSymbol.lean&view=source#L52)

### L56 volumeForm

对点 $v=(a_i,m_i)_i$，将自由生成元送到 $m_1\wedge\cdots\wedge m_d$。自然性由 exteriorMap_iotaMulti 给出，因为外代数映射逐项作用于楔积因子。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FGrothendieckSymbol.lean&view=source&end=57#L56)

### L61 symbolClass

在幺模开子函子上，每个点由 exists_jouanolouRel_of_unimodular 有见证。取与 volumeForm 配对的 detCocycle，再用 cocycleClass 得相对次数 $d$ 的类。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FGrothendieckSymbol.lean&view=source&end=62#L61)

### L68 IsInducedByCoords

条件要求对每个测试 $C$ 及箭头 $\sigma:c\to C$，相对自由群的生成元 $[\sigma]$ 被送到由坐标 $f$ 逐项经 $\sigma$ 取像形成的相对生成元。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FGrothendieckSymbol.lean&view=source&end=75#L68)

### L79 symbolClass_transformation

设 $\alpha,\beta$ 分别由平方零扩张中的坐标组 $f,g$ 诱导，写 $f=(v,\omega)$、$g=(\bar g,\eta)$。假设 $v=M\bar g$，并令 $I=(v_1,\ldots,v_d)$。在模 $I$ 意义下假设 $h_N:\omega\equiv N\eta$ 和 $h_a:\det N\equiv a\det M$，其中 $a\in k$。记 $U$ 为至少一个 $v_i$ 取单位的开子函子。在 $U$ 上可用该单位的逆给出 $v$ 的线性见证。对 $d$ 次外形式 $x$，令 $S(x)$ 为余循环 $(\sigma,\ell_1,\ldots,\ell_d)\mapsto\det(\ell_j)\,\sigma(x)$ 的相对类，其中 $\ell_j$ 是 $v$ 的见证。由 homReprEquiv、detCocycle 及 cocycleClass 构造该类。预合余核投影后，detCochain 逐生成元可加，因此该类对 $d$ 次外形式可加。

若 $v=M\bar g$，每个见证行 $\ell$ 乘 $\sigma(M)$ 就成为 $\sigma(\bar g)$ 的见证，自然性由矩阵乘法与测试同态相容。故应用 pull_cocycleClass，比较这两套见证上的余循环。因 $\det(\ell\,\sigma(M))=\det(\ell)\,\sigma(\det M)$，且外形式按分量取像，得到 $a\,\beta^*[\mathrm dT/T]=S((a\det M)\,\eta_1\wedge\cdots\wedge\eta_d)$。对 $\alpha$ 用同一公式，令 $M$ 为单位矩阵且 $a=1$，得到 $\alpha^*[\mathrm dT/T]=S(\omega_1\wedge\cdots\wedge\omega_d)$。

先证明对任意 $d$ 个模向量 $m_j$，系数 $rv_i$ 乘其楔积后取 $S$ 为零。为此取新坐标组 $g'$，使底环部分为第 $i$ 个标准基向量，模部分为 $m_j$ 且在 $i$ 处换成 $rm_i$。将单位矩阵的第 $i$ 列改为 $v$，所得矩阵把 $\overline{g'}$ 送到 $v$，其行列式为 $v_i$。由于 $g'$ 在每个测试都幺模，其相对箭头为零。以上见证变换公式给出 $S(rv_i\,m_1\wedge\cdots\wedge m_d)=0$。用可加性，系数可推广到整个 $I$。

在外幂的标准基上展开两个分子的差。每个系数是相应两个子式之差。在 $A/I$ 中，$h_N$ 使 $\omega$ 的子式矩阵等于 $N$ 乘 $\eta$ 的子式矩阵。再按 det_mul 和 $h_a$，其行列式等于 $a\det M$ 乘 $\eta$ 的子式。故每个差系数落在 $I$ 内，上一步表明整个差在 $S$ 下为零。 [沿见证映射拉回余循环类](/proof/notes?file=src%2FLib%2FCohomology%2FHodge%2FWitnessCocycles.lean#l181-witnessedpull_cocycleclass) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FGrothendieckSymbol.lean&view=source&end=108#L79)

### L112 symbolClass_one

用 exists_map_extClass_comp，将见证边界短正合列和 detCocycle 给出的一次相对类转到开部自由群的短正合列，得到系数箭头 $\omega$，且该相对类等于扩张类后合 $\omega$ 的零次类。具体地，取幺模点 $v=a+m$，选一维见证 $\ell$ 满足 $\ell a=1$。带该见证的生成元的边界正是开部的 $v$，其行列式余循环值为 $\ell\,\iota(m)=\iota(\ell m)$。由上述引理对系数箭头的逐点公式，$\omega(v)$ 就是此值。取 $w=\ell m$，有 $aw=m$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FGrothendieckSymbol.lean&view=source&end=120#L112)

### L123 affineSpace.snoc

将一维点的唯一坐标附在原 $d$ 维元组的末尾。测试箭头逐项求值，按 comp_snoc 与附加坐标交换。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FGrothendieckSymbol.lean&view=source&end=128#L123)

### L132 symbolClass_succ

设基域特征为零。记 $G$ 为一维幺模开部，$x=a+m$ 为末坐标。附加坐标的映射保持所给开部，因为原元组或末坐标的单位理想都包含于附加后坐标生成的理想。为 $(v,x)$ 选带限制的见证行 $\ell$，要求它对附加后的底环坐标取值 $1$，并且当 $x\notin G$ 时末项为 $0$。若 $v$ 幺模，延长其见证并在末项补零。若 $x$ 幺模，附加后的元组幺模，直接取见证。这个限制在测试箭头下保持。

在见证链上，将同一 $(v,x)$ 送到删去每个见证末项得到的 $v$ 的见证链，再张量 $[x]\in\mathbf Z[\mathbb A^1]/\mathbf Z[G]$。当 $x\in G$ 时该生成元为零，取映射值为零。故该映射自然且与重新编号见证交换：末坐标的像仍在开部时张量为零，否则两侧都按逐项删除末坐标计算。零见证层的映射是相对乘积箭头。用 map_cocycleClass，次数 $d$ 的符号右张量 $\mathbf Z[\mathbb A^1]/\mathbf Z[G]$，拉回并乘 $(-1)^d$ 后，由带限制见证上的余循环 $y$ 表示。

由 symbolClass_one，一维符号是 $G$ 的扩张类后合 $dT/T$ 的系数箭头 $\omega$。杯积中把该扩张类移过次数 $d$ 的符号，extClass_sign_comm 给出 $(-1)^d$，所以原杯积等于 $y$ 的类右合张量后的 $G$ 扩张类，再沿 $1\otimes\omega$ 和外代数乘法推前。这里对齐次类的同一计算可用 TotalH.cup_of、杯积的目标自然性及 Yoneda 结合律核对。

将 $y$ 提升到以未取相对商的 $\mathbf Z[\mathbb A^1]$ 为第二因子的上链。提升在 $d$ 个见证上取 $(-1)^d\det(\mathrm{init}\,\ell_j)$ 乘 $v$ 的体积形式，再张量 $x$ 的自由生成元。投到相对商即回到 $y$。由 exists_map_extClass_comp，后合由次数 $d+1$ 的余循环表示，可从这条上链在边界上的值计算。对 $d+1$ 行见证矩阵 $L$，在最后一列用 sum_minor_eq_mul_det。带边界符号及 $(-1)^d$ 的余子式和为 $a\det L$。当 $x\in G$ 时，边界值可从开部的生成元提升，沿 $\omega$ 取 $\iota(w)$，其中 $aw=m$。乘上 $v$ 的体积形式，得到 $\det L$ 乘附加后元组的体积形式。当 $x\notin G$ 时，见证的最后一列全零，$\det L=0$，边界值用零作提升，仍得同一公式。由 pull_cocycleClass，将这些见证视作附加后元组的见证，所算余循环是次数 $d+1$ 的行列式符号沿附加坐标映射的拉回。 [见证上余循环类的映射](/proof/notes?file=src%2FLib%2FCohomology%2FHodge%2FWitnessCocycles.lean#l166-witnessedmap_cocycleclass) · [扩张类换位的符号](/proof/notes?file=src%2FLib%2FCohomology%2FHodge%2FHodgeSite.lean#l22-totalhextclass_sign_comm) · [通过边界上的提升计算扩张复合](/proof/notes?file=src%2FLib%2FCohomology%2FHodge%2FWitnessCocycles.lean#l157-witnessedexists_map_extclass_comp) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FGrothendieckSymbol.lean&view=source&end=177#L132)
