# 第零层的局部化与 Bessel 约化像

令 $T$ 是共轭稳定的有限位点集，$E_T=\prod_{w\in T}E_w$，$\operatorname{ev}_T$ 取有限阿代尔在 $T$ 的分量。整性在这里要求矩阵与逆矩阵的项都整。以下先把全局层条件改写为局部条件，再通过局部幺幂测度计算 Bessel 子群的有限约化像。 [取分量及位点外整性的定义](#l28-fillingisintegraloff "从这组定义或引理的第一条中文小节开始")

全局主同余层来自选定位点的约化核，大胞分块来自中间块的链接子空间。 [数学证明 · 主同余层的约化描述](/proof/notes?file=src%2FNew%2FFilling%2FLevelBridge.lean#l154-principallevel_eq_unitarylevel) · [数学证明 · 大胞链接确定中间块](/proof/notes?file=src%2FNew%2FFilling%2FStableCells.lean#l96-fillinglink_big_cell_eq_iff)

## 位点外整性与同余

### L28 Filling.IsIntegralOff

矩阵 $x$ 在 $T$ 外整，是指它和它的逆矩阵的每一项，在 $T$ 以外每个局部域的整数环内。这个形式的整性允许在 $T$ 之外把 $x$ 视为格的自同构。 [Lean 源码 · 位点外整性的定义](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=28#L26)

### L32 Filling.cosetAmplitude

固定类 $c,c'$、约化参数 $s$ 和有理项 $\gamma$。对有理 Bessel 幺幂群中的每对 $(u,u')$，若 $h_c^{-1}uh_c$ 在 $T$ 外整，且 $u\gamma(u')^{-1}$ 仍属于 $(c,s,c')$ 对应的项，就计入它的振幅。其他项计零。对这些有序对取和，就是该双陪集的振幅和。 [Lean 源码 · 用两个指示条件取振幅和](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=34#L30)

### L41 Filling.toPlaces

对有限阿代尔酉矩阵逐项取 $T$ 中的局部分量。$T$ 允许取共轭，因而逐项取分量与转置共轭相容。格基的 Gram 矩阵也逐项变成局部格基的 Gram 矩阵，酉关系因此保持，得到到 $E_T$ 上酉群的同态。 [Lean 源码 · 取局部分量的酉群同态](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=42#L39)

### L46 Filling.IsFillingLevel

局部格层 $F$ 须有标准层所需的分块和 Haar 归一化。还要求加法角色为全局角色在 $T$ 的限制，层模数为有限阿代尔模数 $g$ 在 $E_T$ 的像。这两项确保后面的局部相位与约化条件对应到同一个全局项。 [Lean 源码 · 标准层上的角色和模数条件](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=49#L44)

### L52 eventually_mem_integralOff

有限阿代尔 $a$ 按定义只有有限个不整的分量。取这些位点组成的集合 $T_a$，则所有包含 $T_a$ 的有限集 $T$ 都使 $a$ 在 $T$ 外整。 [Lean 源码 · 取不整分量的有限支撑](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=53#L51)

### L57 eventually_isIntegralOff

有限矩阵 $x$ 和 $x^{-1}$ 共有有限项。把每项的不整位点集取并，得到一个有限集。任何更大的 $T$ 都使矩阵和逆矩阵在 $T$ 外同时整。 [Lean 源码 · 对两矩阵全部项取共同的有限集](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=58#L55)

### L63 exists_places_integralOff

给定有限集 $T_0\subset E^\times$，对各 $t,t^{-1}$，以及 $g^{-1},N^{-1}$ 和两个格基换基矩阵，取一个共同的不整位点集。与任意预先指定的有限位点集合并，再加入所有共轭位点。所得 $T$ 共轭稳定，包含预先指定的集合，且这些量全在 $T$ 外整。这说明满足条件的 $T$ 可任意增大。 [Lean 源码 · 在有限个最终整性条件上取共轭闭包](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=67#L60)

### L71 ratToInf_weylElem_mul

固定无穷位 $v$。第 $a$ 个双曲对的框架缩放分别为 $s_a=\kappa_v^{o-a}/\sqrt N$ 与 $s_a^{-1}$。因此将 $w_p:e_a\mapsto p_a e_a^*,\ e_a^*\mapsto\bar p_a^{-1}e_a$ 转入该框架，得到

$$
e_a\longmapsto s_a^2\Phi_v(p_a)e_a^*,\qquad
e_a^*\longmapsto (s_a^2\overline{\Phi_v(p_a)})^{-1}e_a .
$$

其余基向量仍固定。这正是参数为 $s_a^2\Phi_v(p_a)$ 的 Weyl 元。因为 $\mathrm{ratToInf}$ 是群同态，$w_p\sigma$ 的像是此 Weyl 元乘上 $\sigma$ 的像。 [引用定义 · Weyl 元的两列](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean#l45-weylon "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 将 Weyl 矩阵换到无穷位框架](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=74#L71)

### L78 exists_toPlaces_eq

给定局部酉矩阵 $y$，令有限矩阵 $x$ 在 $T$ 上等于 $y$，在 $T$ 外等于恒等矩阵。全局矩阵可写成 $I+\operatorname{ext}_T(y-I)$，其中 $\operatorname{ext}_T$ 以零延拓；逆矩阵用 $y^{-1}$ 同样延拓。共轭稳定性保证延拓与星号相容，因此酉等式在 $T$ 及其外部都成立。由定义 $x$ 在 $T$ 外整。如果 $y$ 属于 Bessel 幺幂部分 $\mathcal U$ 或次数零部分 $\mathcal H$，这些子群的分块矩阵条件在外部也由恒等矩阵满足，因此 $x$ 落在对应全局子群。 [Lean 源码 · 在其余位点以单位矩阵延拓](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=89#L76)

### L91 mem_unitaryLevel_iff

模 $u$ 的酉层要求 $x,x^{-1}$ 整且 $u^{-1}(x-I)$ 的各项整。若该条件全局成立，逐位点限制得到 $T$ 内的模 $u_T$ 条件和 $T$ 外的整性。反过来，$T$ 外已有 $x,x^{-1}$ 整，而 $u^{-1}$ 在 $T$ 外整，所以 $u^{-1}(x-I)$ 在那里也整。加上 $T$ 内的条件即为全局酉层。 [Lean 源码 · 按位点拆分矩阵整性](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=94#L91)

### L96 mem_latStabilizer_iff

对上一条取 $u=1$。在全局与局部，模 $1$ 的酉层分别是相应整格的稳定子，因为 $x$ 整必有 $x-I$ 整。于是全局格稳定子的成员条件等价于 $T$ 外整、以及 $T$ 内属于局部格稳定子。 [Lean 源码 · 模一层就是格稳定子](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=97#L96)

### L102 exists_isFillingLevel

给定共轭稳定的 $T$，设 $A=E_T$，以 $\mathcal O_T$ 记它的整环，记 $\psi_T=\mathrm{charOnPlaces}(T)$。取整的反自伴单位 $i$ 和迹为一的整元 $\tau$，使 $i^2=-1$、$\bar i=-i$、$\tau+\bar\tau=1$。在反自伴空间上取 Haar 测度 $\nu$，令整点集的测度为 $1$。映射

$$
(a,b)\longmapsto \tau i a+b
$$

的逆为 $z\mapsto(-i(z+\bar z),\,\bar\tau z-\tau\bar z)$。两向都保持整性，所以把两份反自伴整点的直积双射到 $\mathcal O_T$。由 Haar 归一化，它把 $\nu\otimes\nu$ 送到 $A$ 的加法 Haar 测度。 [反自伴单位和迹为一的元素](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FAdelicRingDefs.lean#l86-isadelic) · [Lean 源码 · 分解及两种 Haar 测度的相容性](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=116#L105)

$\mathcal O_T$ 对 $\psi_T$ 自对偶。因为每个 $T$ 上的整元是全局整阿代尔的限制，$a\in A$ 与所有 $\mathcal O_T$ 元素配对均得 $1$，等价于其零延拓与所有全局整阿代尔配对均得 $1$。由全局自对偶性，这等价于零延拓整，即 $a\in\mathcal O_T$。用广义指数的倒数定义模数。它在单位上等于局部绝对值的乘积，故矩阵变量代换的 Haar 倍率由行列式给出；各局部分量非零几乎处处成立。平方根逆模数可用各位的 $1+\sqrt{|x_w|^{-1}-1}$ 的乘积作局部可积上界。最后 $\mathcal O_T$ 的指示函数连续、可积，且它的 Fourier 变换由自对偶性仍是同一个指示函数。因此可取 Plancherel 常数 $1$，得到所需的有限位点结构。 [引用引理 · 全局自对偶性](/proof/notes?file=src%2FNew%2FFilling%2FLevelBridge.lean#l142-forall_selfdualchar_mul_eq_one_iff) · [引用引理 · 局部平方根上界可积](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean#l76-locallyintegrable_sqrt_inv_norm) · [Lean 源码 · 校验有限位点结构的各项性质](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=143#L117)

应用局部格层存在引理。$N,g$ 为有理整数，且 $k=(k-6o-13)+2(3o+6)+1$，故可取 $3o+6$ 个额外双曲对及大小 $k-6o-13$ 的正交部分。标准层还要求理想 ζ 和与秩界。局部 ζ 和至多全局整阿代尔的 ζ 和，由 $(o+1)[E:\mathbb Q]\le2^{2o}$ 将其在指数 $3o+5$ 处的 $(o+1)$ 次幂界为 $1+2^{-(o+1)}$。而 $k\ge1000(2o+2)$ 保证 $3o+5<9(o+1)$ 和 $k-6o-13\ge13(o+1)$。 [引用引理 · 给定模数的格层](/proof/notes?file=src%2FNew%2FFilling%2FStandardLevel.lean#l95-integralplaceexists_islatticelevel) · [引用引理 · 局部 ζ 和小于全局 ζ 和](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean#l57-idealzeta_locprod_le) · [引用引理 · 理想 ζ 和的幂界](/proof/notes?file=src%2FLib%2FSiegelWeil%2FMass%2FTorusMajorant.lean#l111-idealzeta_intadeles_pow_le)

还需局部酉群有左右不变 Haar 测度。在全局先对幺模 Hermitian 格作整正交换基，再把 $T$ 外整的部分送到 $T$。每个局部矩阵都有 $T$ 外为恒等的提升，该提升在左右都保持取分量之前的整性区域。由格稳定子的局部判别，该区域中局部整层的原像正是全局标准整层。于是限制 Haar 测度并推前的公式，给出局部左 Haar 测度的逆测度也左不变，故该左 Haar 测度右不变。这样得到了模数为 $g_T$、加性特征为 $\psi_T$ 的标准填充层。 [引用引理 · 幺模格的整正交换基](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FSpaceOperations.lean#l83-exists_orthonormal_%C3%B4) · [引用引理 · Haar 测度的限制与推前](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FHaarModulus.lean#l27-map_restrict_haar_eq) · [Lean 源码 · 构造标准层和不变测度](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=155#L144)

[Lean 源码](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=155#L102)

## Bruhat 大胞上的分块

### L159 termPosition_floorGroup_spec

设 $\sigma$ 固定所有双曲对上的 $e_a,e_a^*$，令 $L=\mathrm{termPosition}(c,c',\sigma)$。在有理坐标中，$L$ 由 $\sigma$ 左乘 $c$ 的格基逆、右乘 $c'$ 的格基得到。两个格基都固定双曲对与 $z$，所以 $L$ 也固定双曲对；同时，计算 $Lz$ 时右格基不改变 $z$。若写 $\sigma z=\omega+az$，其中 $\omega\in X_0$，则 $t=\langle z,\sigma z\rangle=-Na$。左类代表的逆将 $\omega$ 变成 $c^{-1}\omega$，保持 $z$。余下的左格基逆将 $c^{-1}\omega-tz/N$ 转成格基坐标，恰好是 $\mathrm{tailVector}(\bar\pi,t,c^{-1}\omega)$。这就是 $\mathrm{orbitPoint}(\mathrm{top},L^{-1})=Lz$。 [类格基与矩阵位置](/proof/notes?file=src%2FNew%2FFilling%2FLevelBridge.lean#l57-classbasis "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 尾向量的坐标计算](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=169#L159)

保持 Hermitian 范数给出 $\bar\omega\cdot\omega-N|a|^2=-N$。乘以 $N$ 并代入 $a=-t/N$，得 $N\bar\omega\cdot\omega=t\bar t-N^2$。左格基在双曲对上是恒等，且 Weyl 元固定剩余块，故换基与 $w_p$ 的作用相容，得到 $\mathrm{termPosition}(c,c',w_p\sigma)=w_{p_f}L$，其中 $p_f$ 为 $p$ 的有限阿代尔像。 [Lean 源码 · 取 $z$ 列的范数并交换 Weyl 元与换基](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=173#L170)

[Lean 源码](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=173#L159)

### L178 exists_hasSum_cosetAmplitude

设给定链接 $\Lambda$ 的振幅和非零，且 $(c,s,c')$ 的各项所有前导子式非零。和非零给出一个项 $\gamma_0$，它也给出约化类 $s$ 的格稳定子代表。由 Bruhat 大胞分解，有 $\gamma_0=u_0 w_{p_0}\sigma u_0'^{-1}$，其中 $u_0,u'_0\in\mathcal U$，$\sigma$ 固定双曲对。链接在两侧幺幂作用下不变，而 $w_p\sigma$ 的链接只由 $\sigma$ 决定，因此 $\Lambda=\mathrm{link}(w_p\sigma)$ 对每个 $p$ 成立。 [引用引理 · 大胞分解](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean#l517-fillingexists_big_cell_decomp) · [引用引理 · 链接确定中间块](/proof/notes?file=src%2FNew%2FFilling%2FStableCells.lean#l96-fillinglink_big_cell_eq_iff) · [Lean 源码 · 选择一个项和中间块](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=190#L184)

写 $t=\langle z,\sigma z\rangle$。$w_{p_0}\sigma$ 的满框架行列式为 $t\prod_a(p_0)_a$，所以前导子式非零给出 $t\ne0$。框架判别量为 $(\prod_a(p_0)_a\overline{(p_0)_a})(t\bar t-N^2)$，并且在两侧幺幂作用下不变。由于所选项属于 $\mathrm{termsOfLink}(\Lambda)$，判别量非零，故 $t\bar t-N^2\ne0$。上一条的范数等式表明 $|\Phi_v(t)|^2-N^2\ge0$，而域的嵌入保非零，所以在每处都严格大于零。 [引用引理 · 大胞中的框架矩阵与判别量](/proof/notes?file=src%2FNew%2FFilling%2FStableCells.lean#l87-fillingframedisc_weylelem_mul) · [Lean 源码 · 用非零判别量取得严格界](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=205#L189)

用 $(p,u,u')\mapsto u w_p\sigma u'^{-1}$ 参数化整个链接块，仅保留属于 $(c,s,c')$ 的项。对于任意其他项，大胞分解给出一个中间块，链接相同迫使该中间块仍是 $\sigma$，所以参数化覆盖所有项。对固定 $\sigma$，大胞唯一性保证参数化单射。将振幅按该参数化拉回，并在不允许的项上补零。原振幅家族绝对可和性给出拉回家族绝对可和，因此可按 $p$ 分组，得到 $L_p$ 与 $\sum_p L_p=A_\Lambda(c,s,c')$。 [引用引理 · 大胞参数的唯一性](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean#l545-fillingbig_cell_unique) · [引用引理 · 振幅的绝对可和性](/proof/notes?file=src%2FNew%2FFilling%2FAmplitudeSums.lean#l110-summable_amplitude) · [Lean 源码 · 重编指标并按 Weyl 参数分组](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=212#L192)

对一个固定的 $p$，截断和 $\mathrm{cosetAmplitude}_T(w_p\sigma)$ 另要求 $\mathrm{termPosition}(c,c,u)$ 在 $T$ 外整。每个给定的 $u$ 最终满足此条件。于是截断后的每项收敛到未截断项，绝对值由该未截断家族的绝对值支配，其和有限。支配收敛给出 $\lim_T\mathrm{cosetAmplitude}_T(w_p\sigma)=L_p$。 [Lean 源码 · 在 $T$ 增大时对每个 $p$ 用支配收敛](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=208#L205)

[Lean 源码](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=212#L178)

## 局部模数与约化像的阶

### L214 tailVector_evalPlaces

按定义，尾向量是在标准坐标中取 $x-tz/(\pi\bar\pi)$ 后乘格基的逆矩阵。因为 $T$ 共轭稳定，$\operatorname{ev}_T$ 保持加法、乘法和共轭，也把可逆的格基矩阵送到局部格基、把逆送到逆。因此逐项取分量后正是由 $\pi_T,t_T,x_T$ 构造的尾向量。 [尾向量的定义](/proof/notes?file=src%2FNew%2FFilling%2FStandardLevel.lean#l21-tailvector) · [Lean 源码 · 取分量穿过各矩阵运算](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=217#L214)

### L222 IntegralPlace.md_evalPlaces_rpow_half

设 $x\in E^\times$，$x$ 与 $x^{-1}$ 均在 $T$ 外整。令 $I_T(x)$ 为 $T$ 处整环相对于 $x$ 所缩放整环的广义指数。乘积公式不等式给出 $\sqrt{I_T(x)}\le\prod_v|\Phi_v(x)|$。把它用于 $x^{-1}$，再用 $I_T(x^{-1})=I_T(x)^{-1}$ 与 $\Phi_v(x^{-1})=\Phi_v(x)^{-1}$，便得到反向不等式。由于有限位点模数等于广义指数的倒数，

$$
\mathrm{md}(\operatorname{ev}_T x)^{1/2}
=I_T(x)^{-1/2}
=\left(\prod_v|\Phi_v(x)|\right)^{-1}.
$$

[引用引理 · 广义指数乘积公式不等式](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FFinitePlaceDensity.lean#l134-sqrt_genindex_le_prod_norm) · [Lean 源码 · 对元素及其逆取界](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=229#L222)

### L231 IsFillingLevel.mem_principalLevel_iff

全局主层是模 $g$ 的酉层。局部标准层的模数正是 $g_T$。将模 $u$ 的整性分解用于 $u=g$，其中 $g^{-1}$ 在 $T$ 外整，就得到 $x$ 属于全局主层当且仅当 $x$ 在 $T$ 外整且 $x_T\in K_T(g)$。 [Lean 源码 · 局部标准层与主同余条件的等价](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=233#L231)

### L235 IsFillingLevel.reduction_eq_iff

设 $k,l$ 都在全局格稳定子中。它们约化相同当且仅当 $k^{-1}l$ 在约化的核中，即在全局主层中。差元自动在 $T$ 外整，因此上一条把核条件等价成 $k_T^{-1}l_T\in K_T(g)$。 [Lean 源码 · 把约化相同化为差元属于核](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=238#L235)

### L240 IsFillingLevel.psi_simpleRootSum_eq_unipotentChar

简单根坐标是若干矩阵项的和，故与取分量可交换。若 $x$ 在 $T$ 外整，则这些项在 $T$ 外均整，乘以 $g^{-1}$ 后仍整。将 $g_T^{-1}\mathrm{simpleRootSum}(x_T)$ 以零延拓，与 $g^{-1}\mathrm{simpleRootSum}(x)$ 的差是整阿代尔。自对偶特征在整阿代尔上取值 $1$，因此局部字符的值等于全局幺幂字符。 [引用引理 · 局部字符与全局字符相容](/proof/notes?file=src%2FNew%2FFilling%2FGlobalSieve.lean#l26-fillingcharonplaces "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 简单根坐标上的字符等式](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=243#L240)

### L245 IsFillingLevel.md_g

$g$ 是正有理整数，故每个无穷位的绝对值都等于 $g$。由于 $g$ 和 $g^{-1}$ 在 $T$ 外整，将局部模数公式用于 $g$，得到 $\mathrm{md}(g_T)^{1/2}=g^{-f}$。平方即得 $\mathrm{md}(g_T)=g^{-2f}$。 [Lean 源码 · 对 $g$ 运用模数公式](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=247#L245)

### L249 IsFillingLevel.g_pow_mul_unipotentMass

在第 $l$ 层，局部幺幂因子为 $\mathrm{md}(g_T)^{k+1+2(o-l-1)+1/2}$，$0\le l<o$。因此幺幂质量为

$$
\prod_{l=0}^{o-1}\mathrm{md}(g_T)^{k+1+2(o-l-1)+1/2}
=g^{-2f o(k+o+1/2)}
=\mathrm{unipOrder}^{-1}.
$$

各因子严格为正且有限，乘上 $\mathrm{unipOrder}$ 得 $1$。 [单层模数](/proof/notes?file=src%2FNew%2FRealPlace%2FLevelGauge.lean#l89-levelfloormodulus) · [Lean 源码 · 对所有层的指数求和](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=253#L249)

### L258 IsFillingLevel.card_reducedImage_mul

设测度 $\mu$ 几乎处处由 $B$ 中在 $T$ 外整的点的 $T$ 分量承载，并且在这些分量所给出的右平移下不变。对约化像 $\overline B$ 中每个 $s$，取全局格稳定子中的代表 $k_s\in B$。在局部，陪集 $K_T(g)k_{s,T}^{-1}$ 两两不交。若有交点，则 $k_{s,T}^{-1}k_{t,T}$ 在 $K_T(g)$ 中，由约化相等判据必有 $s=t$。每个陪集的 $\mu$ 测度是 $\mu(K_T(g))$。 [Lean 源码 · 取约化代表并检查陪集互斥](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=264#L255)

对 $\mu$ 几乎处处的 $z=x_T$，其中 $x\in B$ 在 $T$ 外整，若 $z$ 在 $K_T$，则 $x$ 属于全局格稳定子。以 $x^{-1}$ 的约化类取 $s$，于是 $z k_{s,T}\in K_T(g)$，也就是 $z$ 属于上述陪集。反之这些陪集都包含于 $K_T$。因此它们在 $\mu$ 意义下分割 $K_T$。由可加性，

$$
\mu(K_T)=|\overline B|\,\mu(K_T(g)).
$$

[Lean 源码 · 证明陪集覆盖并把测度化为基数乘公因子](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=269#L265)

[Lean 源码](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=269#L258)

### L275 card_reducedImage_besselS

选择足够大的 $T$ 构造局部标准层。令 $\mu_{\mathcal U}$ 为各双曲层的 Heisenberg 测度卷积。它由局部 $\mathcal U$ 承载，且在 $\mathcal U_T$ 下右平移不变。局部 $\mathcal U$ 的每个点可提升为在 $T$ 外整的全局 $\mathcal U$ 点。将陪集公式用于 $B=\mathcal U$，其中标准层的卷积公式给出 $\mu_{\mathcal U}(K_T)=1$ 以及 $\mu_{\mathcal U}(K_T(g))=\mathrm{unipOrder}^{-1}$。所以 $|\overline{\mathcal U}|=\mathrm{unipOrder}$。 [引用引理 · 逐级卷积在酉层的质量](/proof/notes?file=src%2FNew%2FFilling%2FStandardLevel.lean#l218-integralplaceisstdlevelascconv_unitarylevel) · [Lean 源码 · 对幺幂部分使用陪集公式](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=290#L275)

Bessel 子群的每个元素有分解 $u h$，其中 $u\in\mathcal U,h\in\mathcal H$。若 $u h$ 属于格稳定子，则分块整性使 $h$ 也属于格稳定子，进而 $u=(u h)h^{-1}$ 同样属于。于是乘法 $\overline{\mathcal U}\times\overline{\mathcal H}\to\overline{\mathcal S}$ 满射。若 $\bar u=\bar h$，差元 $u^{-1}h$ 属于主层，分块同余再次给出 $h$ 属于主层，故两边都等于约化单位元。两像交集平凡，所以乘法也是单射。由此得到

$$
|\overline{\mathcal S}|=|\overline{\mathcal H}|\,|\overline{\mathcal U}|
=|\overline{\mathcal H}|\,\mathrm{unipOrder}.
$$

[引用引理 · 乘积的同余条件传给次数零部分](/proof/notes?file=src%2FLib%2FAdelic%2FPoincare%2FBesselSubgroup.lean#l65-besselh_apply_eq_or "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 约化像的乘法双射](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=296#L285)

[Lean 源码](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=296#L275)

## 把局部相关积分展开成振幅和

### L302 IsFillingLevel.correlation_smul_eq_cosetAmplitude

令 $\gamma=w_p\sigma$，$L=\mathrm{termPosition}(c,c',\gamma)$，$L_c(u)=\mathrm{termPosition}(c,c,u)$。假定 $L$ 在 $T$ 外整，局部两个陪集代表满足 $k_T^{-1}ab^{-1}\in K_T(g)$。把有限积分的变量右乘 $a$，由 Haar 不变性，局部两个相位变为 $\phi(x_T)$ 和 $\phi(\xi_T)$，其中 $\phi$ 为局部 Bessel 相位，$x$ 是积分点在 $T$ 外整的提升，$\xi=L^{-1}x k$。第二个相位用了 $\phi$ 在右乘 $K_T(g)$ 时不变。全局的 $\xi$ 也在 $T$ 外整。此时有限和无穷积分乘积的被积张量，除去固定头部因子，正是 $\phi(x_T)\overline{\phi(\xi_T)}\,K_\gamma(y)$。 [引用定义 · 有限 Bessel 向量的坐标](/proof/notes?file=src%2FNew%2FFilling%2FTopFloor.lean#l96-levelintermediategroupbesselvector) · [引用引理 · 相位在右同余类上不变](/proof/notes?file=src%2FNew%2FFilling%2FTopFloor.lean#l52-integralplacephase_mul_of_mem_unitarylevel) · [Lean 源码 · 识别有限 Weyl 元并移动积分变量](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=351#L338)

写 $\beta_c$ 为类的截断函数，并置

$$
B_c(x,u;y)=1_{L_c(u)x\in K(g)}\,\beta_c(u_\infty y)
\qquad (u\in\mathcal U(E)).
$$

若 $\phi(x_T)\ne0$，局部 $x_T$ 属于某个 $u_TK_T(g)$。将这个 $u_T$ 提升为在 $T$ 外整的幺幂点，再用有理幺幂逼近，得到 $v\in\mathcal U(E)$，使 $L_c(v)^{-1}x\in K(g)$。因而 $L_c(u)x\in K(g)$ 等价于 $uv\in\mathcal U_c(g)$。以 $u=w v^{-1}$ 重编指标，类截断的分割恒等式给出 $\sum_u B_c(x,u;y)=1$。另一方面，只要该同余条件成立，就有 $\phi(x_T)=\chi_{\mathcal U}(u_f)^{-1}$。因为 $\phi(L_c(u)_T x_T)=1$，而左乘幺幂元使相位乘上该元的简单根字符，类代表所在次数零部分不改变简单根和。 [引用引理 · 幺幂逼近](/proof/notes?file=src%2FNew%2FFilling%2FNearTerms.lean#l152-fillingexists_rat_approx_unipotentchar_eq) · [引用引理 · 类截断函数的分割恒等式](/proof/notes?file=src%2FNew%2FFilling%2FBoxPartition.lean#l507-fillingtsum_classcutoff_eq_one) · [Lean 源码 · 计算相位并证明截断和等于一](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=332#L310)

对 $u,u'\in\mathcal U(E)$，令 $\gamma'=u\gamma u'^{-1}$。条件 $L_c(u)x\in K(g)$ 与 $L_{c'}(u')\xi\in K(g)$ 同时成立，等价于 $L_c(u)$ 在 $T$ 外整、$L_c(u)_T x_T\in K_T(g)$，且 $\gamma'$ 是 $(c,\bar k,c')$ 的项。设 $A=L_c(u)x$、$D=L_{c'}(u')\xi$，则 $\mathrm{termPosition}(c,c',\gamma')=A k D^{-1}$。当 $A\in K(g)$ 时，由 $K(g)$ 在格稳定子中的正规性，$\gamma'$ 的约化等于 $\bar k$ 当且仅当 $D\in K(g)$。前两个条件则正是把 $A\in K(g)$ 分别读取于 $T$ 外与 $T$ 内。 [Lean 源码 · 将两套截断条件互相替换](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=360#L349)

此时无穷 Bessel 核满足

$$
K_{\gamma'}(u_\infty y)
=\chi_{\mathcal U}(u_f)^{-1}\chi_{\mathcal U}(u_f')\,K_{\gamma}(y)
=\phi(x_T)\overline{\phi(\xi_T)}\,K_{\gamma}(y).
$$

第二个类的截断变量也变为 $u'_\infty\gamma_\infty^{-1}y$。因此局部被积张量可以逐点展开为对 $u,u'$ 的和，每项带两个因子 $B_c(x,u;y)$、$B_{c'}(\xi,u';\gamma_\infty^{-1}y)$。被积张量非零时，两组因子的各自总和为 $1$；被积张量为零时，每项同为零。 [引用引理 · 幺幂移动下的 Bessel 核](/proof/notes?file=src%2FNew%2FFilling%2FAmplitudeSums.lean#l46-besselkernel_besselu_mul) · [Lean 源码 · 逐点展开为两个截断和的乘积](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=369#L361)

每项的有限积分是 $K_T(g)$ 的测度，无穷积分再以 $y\mapsto u_\infty y$ 换元，就是 $\gamma'$ 的振幅。换序合法，因为 $u,u'\mapsto\gamma'$ 由大胞唯一性单射，所有这些项的绝对振幅之和由原振幅绝对可和界控制，而 $K_T(g)$ 的测度有限。因此逐项积分再求和正好得到 $M(K_T(g))\,\mathrm{cosetAmplitude}_T(\gamma)$，最后恢复固定的头部密度因子。 [Lean 源码 · 提出同余层测度并验证绝对可积性](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=376#L370) · [Lean 源码 · 每个被积项的积分](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=345#L333)

[Lean 源码](/?file=src%2FNew%2FFilling%2FGlobalToLocal.lean&view=source&end=376#L302)
