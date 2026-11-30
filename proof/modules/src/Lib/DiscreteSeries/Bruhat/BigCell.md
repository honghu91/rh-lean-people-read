# Heisenberg 分层、群测度与大 Bruhat 胞腔

$H_l,Q_l,\mathcal N_{<l}$ 分别为层稳定子、标架前缀的单位三角群与较早层的幺幂群。第 $a$ 层的局部幺幂群为 $\mathcal N_a=H_a\cap\mathcal N_{<a+1}$。下标从零计。 [标架层群的定义与证明](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean)

## 积测度与核算子

### L24 lintegral_pi_prod

设 $f_i$ 都非负可测，$\mu_i$ 都 σ 有限。对有限指标数归纳。空指标的乘积和积分均为 $1$。加入一个指标后，Tonelli 将其积分与其余坐标分开，由于 $f_i$ 只依赖自身坐标，得到新因子 $\int f_i\,d\mu_i$ 乘旧积分。故积测度下的乘积函数积分等于各积分之积。 [Lean 源码 · 展开有限积测度的逐坐标积分](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=28#L21)

### L30 enorm_toReal_smul_le

若扩展非负实数 $x$ 有限，则 $x$ 的实值乘向量的扩展范数恰为 $x\|v\|$。若 $x=+\infty$，转为实数时取 $0$，左边为零，故仍不超过右边。 [Lean 源码 · 有限值与无穷值](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=31#L30)

### L33 integrable_toReal_smul

$\phi$ 可测使其实值版本可测，因而同几乎强可测的 $F$ 作数乘后仍几乎强可测。上一条给其范数由 $\phi\|F\|$ 控制，后者的非负积分按假设有限，故数乘后的函数可积。 [Lean 源码 · 强可测性和有限范数积分](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=35#L33)

### L37 measurable_integral

联合可测的函数取值在第二可数的 Borel 范数空间中，因此联合强可测。以固定的 $s$ 有限测度对第二变量作 Bochner 积分，参数积分仍强可测，从而可测。 [Lean 源码 · 可测性经参数积分保持](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=39#L37)

### L43 IsL2Contraction

对核族 $k_i(x,y)$，定义算子输出的第 $i$ 分量为 $\int \phi(y)k_i(x,y)\,d\mu(y)$。收缩条件要求对每个有界可测的 $\phi$，输出各分量的平方模求和后对 $m$ 积分，至多是 $\int|\phi|^2\,dn$。 [Lean 源码 · 输入输出的平方积分条件](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=44#L41)

### L49 IsL2Contraction.pi

假设每个坐标上的核满足收缩，且固定输出点时核在输入变量中可积。对坐标数归纳，从空乘积开始。分离首坐标，固定其余输出点 $x'$ 和分量指标 $i'$。先对其余输入变量积分，得到关于首输入 $y_0$ 的函数

$$
h_{x',i'}(y_0)=\int \phi(y_0,y')\prod_{v\ne0}k_{v,i_v}(x_v,y_v)\,d\mu'(y').
$$

由 $\phi$ 有界、核模的积可积，这个函数关于 $y_0$ 有界且可测，Fubini 也允许随后积首变量。对它用首坐标的收缩，再对 $i',x'$ 求和积分。Tonelli 把 $n_0$ 的输入积分移到外层。固定 $y_0$ 时，其余输出的平方积分由归纳限在 $\int|\phi(y_0,y')|^2\,dn'(y')$。最后对 $n_0$ 积分即得积核的界。 [Lean 源码 · 分离首坐标并逐坐标使用收缩](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=67#L46)

### L71 padTuple

将长度 $n$ 的元组延为自然数序列。前 $n$ 项保留原值，第 $n$ 项取指定的 $t$，更后的项都取 $1$。 [Lean 源码 · 三段式补齐](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=71#L69)

### L74 unitOrOne

对环元素 $c$，若它可逆，返回值为 $c$ 的单位元。否则返回单位群的 $1$。 [Lean 源码 · 把环元素转成单位群的取值](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=74#L73)

### L76 unitOrOne_val

当输入来自单位元时，可逆分支必成立，返回的单位与原单位有相同的底层值，故相等。 [Lean 源码 · 可逆分支在单位群上为恒等](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source#L76)

### L78 continuousAt_unitOrOne

若单位群的取值嵌入是开嵌入，则在任一单位的邻域中，可逆分支始终成立。此时返回单位的底层值就是输入，利用开嵌入的连续性判据可得在该点连续。 [Lean 源码 · 用单位群开嵌入检验连续性](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=79#L78)

## 根坐标与 Heisenberg 元

### L88 Filling.besselCharMatrix

对每对相邻标架向量 $e_a,f_{a+2}$，链矩阵取两个贡献。一个在行 $f_{a+2}$、列 $e_a$ 放置 $1$，另一个在行 $e_a^*$ 放入 Gram 矩阵的 $f_{a+2}$ 行。对所有 $a$ 相加。 [Lean 源码 · 按相邻标架坐标构造矩阵](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=89#L86)

### L93 Filling.trace_besselCharMatrix_mul

展开 $\operatorname{tr}(Cu)$，第一类矩阵项给 $\sum_a u_{e_a,f_{a+2}}$，即 $\operatorname{simpleRootSum}(u)$。第二类给 $\sum_a (Ju)_{f_{a+2},e_a^*}$。由等距性 $Ju=(u^{-1})^*J$，而 $J$ 在 $e_a^*$ 的列只有第 $e_a$ 项等于 $1$。所以第二部分是 $\operatorname{simpleRootSum}(u^{-1})$ 的共轭。 [Lean 源码 · 展开迹并以等距恒等式代换](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=97#L93)

### L99 Filling.simpleRootSum_inv

在 Bessel 子群上，标架超对角根和对乘法可加。$u$ 与 $u^{-1}$ 相乘给单位元，其根和为零，因此 $\operatorname{simpleRootSum}(u^{-1})=-\operatorname{simpleRootSum}(u)$。 [Lean 源码 · 对逆元应用根和的可加性](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=100#L99)

### L123 TraceOne.heisenbergElem

给定 $v$ 在第 $a+1$ 层余空间中及斜元 $\beta$，定义 $\nu_a(v,\beta)$ 为参数 $x=e_a$、$u=-v$、$\varsigma=\tau h(v,v)-\beta$ 的 Eichler 变换。$x$ 各向同性，并与 $v$ 正交。由于 $\tau+\bar\tau=1$、$\bar\beta=-\beta$，有 $\varsigma+\bar\varsigma=h(v,v)$，因此确为酉元。 [Eichler 变换保形式的条件](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FEichlerMaps.lean#l29-exists_unitary_eq_eichlermap) · [Lean 源码 · 将迹一元代入 Eichler 参数](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=125#L121)

### L127 heisenbergElem_mulVec

对任意向量 $w$，$h(e_a,w)=w_{e_a^*}$。代入 Eichler 作用式得到

$$
\nu_a(v,\beta)w=w+w_{e_a^*}v+
\bigl((\beta-\tau h(v,v))w_{e_a^*}-h(v,w)\bigr)e_a .
$$

[Lean 源码 · 展开向量作用](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=130#L127)

### L133 heisenbergElem_mem_floorUnipotent

对于较早层的基向量，$w_{e_a^*}=0$ 且 $h(v,w)=0$，所以 $\nu_a(v,\beta)$ 固定这些列，属于 $H_a$。其非恒等矩阵项只能把 $e_a^*$ 送至较早的级数，或把余空间向量加上 $e_a$ 的倍数，所以满足 $\mathcal N_{<a+1}$ 的单位三角条件。 [Lean 源码 · 按作用式检查两个子群](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=134#L132)

### L138 mul_heisenbergElem

设 $s\in H_{a+1}$。它固定 $e_a,e_a^*$，在余空间上作用，并保持 Hermitian 配对。将上一式中的 $w$ 换为 $s^{-1}w$，再对输出乘 $s$。$w_{e_a^*}$ 和 $\beta$ 不变，$v$ 替换为余块作用后的 $sv$，因而 $s\nu_a(v,\beta)=\nu_a(sv,\beta)s$。 [余块保持的证明](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean#l181-inclmatrix_mulvec_floor_block) · [Lean 源码 · 保形式作用与 Heisenberg 坐标](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=142#L138)

### L144 heisenbergElem_mul

连续应用两次向量作用。$\nu_a(v,\beta)\nu_a(w,\gamma)$ 的余空间参数为 $v+w$。在作用于 $e_a^*$ 时，$e_a$ 的系数为 $\beta+\gamma-\tau(h(v,v)+h(w,w))-h(v,w)$。将 $\tau h(v+w,v+w)$ 加回去，所需斜元参数为

$$
\beta+\gamma+\tau h(w,v)-\bar\tau h(v,w)
=\beta+\gamma+\operatorname{skewPart}(\tau h(w,v)).
$$

在余空间向量和其他基列上的作用也与这个新参数一致，故得到群乘法公式。 [Lean 源码 · 计算乘积的全部矩阵项](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=146#L144)

### L150 exists_col_eq_heisenbergElem

设 $g\in H_a$，输入是第 $a$ 双曲对中一个基向量乘 $c$，其像 $w$ 在对偶坐标 $e_a^*$ 上恰取 $1$。较早层坐标全零，故 $w=e_a^*+v+d e_a$，其中 $v$ 在余空间中。因为输入是各向同性向量，$h(w,w)=0$，于是 $d+\bar d=-h(v,v)$。令 $\beta=d+\tau h(v,v)$。它是斜元，也等于 $\operatorname{skewPart}(\bar\tau d)$。代入 $\nu_a(v,\beta)e_a^*$ 的公式，正得到 $w$。 [Lean 源码 · 分离余空间和由零平方确定斜元](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=157#L148)

### L161 exists_heisenbergElem_mem_floorGroup

设 $g\in Q_{a+1}\cap H_a$。对偶行条件给 $ge_a^*$ 的第 $e_a^*$ 项为 $1$，故可用上一条取 $\nu\in\mathcal N_a$ 使 $\nu e_a^*=ge_a^*$。$g^{-1}\nu$ 已在 $H_a$ 内，并固定 $e_a^*$。它也在 $Q_{a+1}$ 中，与 $H_a$ 的组合使它固定新增的标架向量 $e_a$。因此所有层数小于 $a+1$ 的列都被固定，得到 $g^{-1}\nu\in H_{a+1}$。 [对偶行的条件](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean#l235-unitrigroup_dual_row) · [Lean 源码 · 匹配一列并验证下一层稳定子](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=167#L159)

### L169 exists_floorGroup_mul_floorUnipotent

设 $s\in Q_{l+1}\cap H_l$。若 $l<\varrho$，对 $s^{-1}$ 用上一条，取 $\nu$ 使 $s\nu\in H_{l+1}$，于是 $s=(s\nu)\nu^{-1}$，第二因子在 $\mathcal N_l$。若 $l=\varrho$，$Q_{\varrho+1}\cap H_\varrho=H_{\varrho+1}$，可取单位幺幂因子。更高层上，完整幺幂群与 $H_l$ 的交为单位子群，因此同样有分解。 [Lean 源码 · 按是否还有双曲对分情况](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=172#L169)

### L174 exists_floorGroup_mul_unipotentBelow

对 $j$ 归纳，欲写 $s\in Q_j$ 为 $\gamma\nu$，其中 $\gamma\in H_j$、$\nu\in\mathcal N_{<j}$。$j=0$ 时 $H_0$ 是全群，取 $\nu=1$。若 $s\in Q_{j+1}$，也在 $Q_j$，所以先作上述分解。因为 $\nu$ 在每个 $Q_l$ 中，$\gamma=s\nu^{-1}\in Q_{j+1}\cap H_j$。再写 $\gamma=g n$，$g\in H_{j+1}$、$n\in\mathcal N_j$。乘积 $n\nu$ 属于 $\mathcal N_{<j+1}$，即完成归纳。 [Lean 源码 · 每步把一个 Heisenberg 因子移到右侧](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=179#L174)

### L184 mem_besselS

Bessel 子群是最后标架前缀对应的 $Q_{\varrho+1}$，其分解给 $s=h\nu$，其中 $h\in H_{\varrho+1}$ 是 Bessel 紧因子，$\nu$ 在 Bessel 幺幂群。$h$ 共轭保持这个幺幂群，所以也可写 $s=(h\nu h^{-1})h=uh$。反之两个因子都在 $Q_{\varrho+1}$ 中，其积也在。 [Lean 源码 · 由层分解换成幺幂因子在左](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=187#L181)

### L191 besselS_le_normalizer_besselU0

设 $s$ 在 Bessel 子群，$u$ 是固定每个标架向量的 Bessel 幺幂元。$s$ 归一化整个 Bessel 幺幂群，所以共轭仍为幺幂元。$s$ 保持标架张成的空间，$u$ 在该空间的作用为恒等，故 $sus^{-1}$ 也固定每个标架向量。于是 $s$ 归一化固定标架的幺幂子群。 [Lean 源码 · 同时检查幺幂性和标架作用](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=195#L189)

### L199 unipotentBelow_induction

$\mathcal N_{<0}$ 只有单位元，起始条件适用。对 $s\in\mathcal N_{<j+1}$，因为 $s\in Q_j$，可先写 $s=\gamma\nu$，其中 $\gamma\in H_j$、$\nu\in\mathcal N_{<j}$。由 $\gamma=s\nu^{-1}$ 也在 $\mathcal N_{<j+1}$，故 $\gamma\in\mathcal N_j$。对 $\nu$ 用归纳条件，再对左乘 $\gamma$ 用递推条件，得到 $C(j+1,s)$。 [Lean 源码 · 分离新增的幺幂层](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=203#L197)

### L206 exists_eq_heisenbergElem_of_mem

给定 $g\in\mathcal N_a$，取 $\nu_a(v,\beta)$ 使 $g^{-1}\nu_a(v,\beta)\in H_{a+1}$。这个乘积也在 $\mathcal N_{<a+1}$。两者的交是单位子群，故 $g^{-1}\nu_a(v,\beta)=1$，得到所需参数化。 [两类子群的交平凡](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean#l145-eq_one_of_mem_floorgroup_inf) · [Lean 源码 · 用平凡交使两个幺幂元相同](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=209#L205)

### L211 heisenbergElem_inv

在乘法公式中取第二份向量为 $-v$，第二份斜元为 $\operatorname{skewPart}(\tau h(v,v))-\beta$。两个向量相消，乘法出现的斜修正为 $-\operatorname{skewPart}(\tau h(v,v))$，恰好使中心坐标也为零。因此这份参数给逆元。 [Lean 源码 · 代入群乘法得到单位元](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=213#L211)

### L217 simpleRootSum_conj_heisenbergElem

设 $s\in H_{a+1}$。共轭把向量参数 $v$ 换为 $sv$。第 $a$ 层幺幂元的超对角根和只有相邻的第 $a$ 项可能非零。把 $f_{a+2}$ 代入 Heisenberg 作用式，该根项为 $-h(sv,f_{a+2})$。因 $s$ 保形式，它等于 $-h(v,s^{-1}f_{a+2})$，即与轨道点的配对。 [只有这一层的根坐标可非零](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean#l148-floorunipotent_superdiag_eq_zero) · [Lean 源码 · 取唯一根项并移走等距变换](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=222#L215)

## 余空间的基与体积

### L231 floorVolume

第 $l$ 层余空间 $V_l$ 保留层数至少为 $l$ 的坐标。给这些坐标空间取体积，再以在其他坐标补零的包含映射推前到全空间，定义层体积。 [Lean 源码 · 从余空间的积体积推前](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=232#L229)

### L236 HyperbolicBasis

对 $V_\varrho=X_0\oplus A z$，给一组由 $m+1$ 对双曲向量和 $\iota$ 个正交归一向量组成的列标架。要求其 Gram 矩阵为标准直和，列数与原空间维数满足 $k+1=|\iota|+2m+2$，且原中间块的行列式模数为 $1$。后面用这些条件推出保体积。 [Lean 源码 · Gram 条件、坐标数与模数条件](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=240#L234)

### L248 Place.weylLaw

设 $d_l=k+1+2(\varrho-l-1)$，自然数减法按零截断。在标量 $c$ 的体积测度乘密度 $\operatorname{md}(c)^{d_l}$，再以 $c\mapsto w_l(c)^{-1}$ 推前，得到该层的 Weyl 分布。 [Lean 源码 · 模数密度与推前](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=249#L246)

### L251 measurePreserving_inclMatrix

若 $g$ 是坐标指标的双射，包含矩阵的向量作用只是按双射重排坐标。每个坐标用同一标量体积，故重排保积测度。 [Lean 源码 · 把包含矩阵识别为坐标重排](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=252#L251)

### L255 gram_inclMatrix

包含矩阵 $E_g$ 第 $j$ 列为 $g(j)$ 处的单位向量。于是 $(E_g^*JE_g)_{ij}=J_{g(i),g(j)}$，即按 $g$ 同时选取行列所得的子矩阵。 [Lean 源码 · 按两侧单位列取条目](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=256#L254)

### L258 map_inclMatrix_eq_floorVolume

若 $f$ 单射且其像正好是层数至少 $l$ 的指标，$f$ 给源坐标与余空间坐标的双射。先按它重排后再作标准包含，就等于直接用 $f$ 的包含矩阵。重排保体积，故两个推前都给 $\operatorname{floorVolume}(l)$。 [Lean 源码 · 用像的描述构造指标双射](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=261#L258)

### L265 FloorPairs

在 $V_b$ 的局部基中，先留出中间标架指定的一对双曲向量。其余双曲对来自中间标架的 $m$ 对和原空间中层数至少 $b$ 的双曲对，以不交并作指标。 [Lean 源码 · 两组剩余双曲对的指标](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=265#L263)

### L269 HyperbolicBasis.floorBasis

用中间部分的给定基和余下双曲对的原基拼出 $V_b$ 的基。先给中间部分作用基矩阵、给其他双曲部分作用恒等，再重排为「指定双曲对、其余第一半、正交归一部分、其余第二半」的列顺序，并嵌入全空间。 [Lean 源码 · 分块基变换、重排与包含](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=272#L267)

### L274 HyperbolicBasis.gram_floorBasis

限制全空间 Gram 矩阵到余坐标，得到中间 Gram 矩阵和剩余双曲块的直和。用给定基变换中间块，得到其标准的双曲对与正交归一块。重排双曲坐标只改变各对在矩阵中的位置，最后给规定的标准 Gram 矩阵。 [Lean 源码 · 两次对子块取 Gram 并代入中间基条件](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=277#L274)

### L281 HyperbolicBasis.measurePreserving_mulVec

由列数等式重排坐标，把基矩阵 $E$ 看成方阵。$E^*TE$ 为标准 Gram 矩阵，其平方为单位矩阵，所以 $\det E$ 为单位。对 Gram 等式取行列式和局部模数，利用 $T$ 的行列式模数为 $1$、模数在共轭下保持，得到 $\operatorname{md}(\det E)^2=1$，故 $\operatorname{md}(\det E)=1$。线性映射推前的行列式公式于是给保体积。 [Lean 源码 · 从 Gram 等式得到线性映射的 Jacobian](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=288#L279)

### L290 HyperbolicBasis.map_floorBasis_volume

列重排和分块重新组合保持积体积，中间块的基变换由上一条保体积，其他块用恒等。最后包含进全空间正是层体积的推前定义，所以 $F.\operatorname{floorBasis}$ 的推前等于 $\operatorname{floorVolume}(b)$。 [Lean 源码 · 逐段合成保测度映射](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=295#L290)

## Heisenberg 测度及其平移

### L302 Place.heisenbergMeasure

若 $l<\varrho$，用局部体积测度和斜中心 Haar 测度的积，沿 $(v,\beta)\mapsto\nu_l(v,\beta)$ 推前得到 $\eta_l$。若已越过双曲层，定义为单位点质量。 [Lean 源码 · 以 Heisenberg 坐标推前积测度](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=303#L300)

### L305 measurableSet_floorGroup

$H_l$ 由指定坐标等于单位矩阵对应项的条件定义。每个条件是连续函数的闭纤维，交集闭，所以 $H_l$ 可测。 [Lean 源码 · 矩阵条目等式给闭集](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=306#L305)

### L308 heisenbergMeasure_eq_dirac_one

当 $l\ge\varrho$，定义直接取后一分支，得到 $\eta_l=\delta_1$。 [Lean 源码 · 无双曲对时的分支](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=310#L308)

### L312 continuous_orbitPoint

群取逆、读出矩阵和乘固定向量都是连续的，故 $g\mapsto g^{-1}f_{b+1}$ 连续。 [Lean 源码 · 连续运算的复合](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=313#L312)

### L316 Heisenberg 测度的 s 有限实例

有双曲对时，源积测度为 s 有限，推前保持 s 有限。其余情形是有限的点质量，也满足条件。 [Lean 源码 · 对两种测度分支验证 s 有限](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=317#L315)

### L319 isClosedEmbedding_unitary_coe

可逆 Hermitian 矩阵所定义的酉条件 $g^*Jg=J$ 是矩阵空间中的闭等式，逆矩阵可由 $J^{-1}g^*J$ 恢复。故忘记酉结构后的包含既是拓扑嵌入，又有闭像。 [Lean 源码 · 应用酉群到矩阵空间的闭嵌入](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=321#L319)

### L323 measurable_unitary_of_coe

闭嵌入是可测嵌入，其定义域的 Borel 结构正由矩阵坐标拉回。因此若群值函数的矩阵版本可测，群值函数自身也可测。 [Lean 源码 · 用可测嵌入检验可测性](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=325#L323)

### L327 continuous_weylElem

长度固定且参数为单位时，每一矩阵项要么固定，要么是某个单位坐标的值或共轭后取逆。所有这些参数函数连续，所以矩阵映射连续。用闭嵌入的连续性判据得群值映射连续。 [Lean 源码 · 按固定矩阵位置检验连续性](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=330#L327)

### L334 measurable_floorWeyl

此处参数允许是任意标量。单位群的底层值嵌入可测，且像可测，因此「参数是单位」是可测条件。两个分支的矩阵项分别由固定值、该参数或可测的环逆给出，故各项可测，再用酉群的可测嵌入。 [Lean 源码 · 可逆分支和逐坐标可测性](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=339#L332)

### L341 continuous_heisenbergElem

Eichler 矩阵的各项由参数、标量共轭、配对与矩阵代数运算给出，故连续。通过酉群闭嵌入，得参数到 Heisenberg 元的映射连续。 [Lean 源码 · 展开 Eichler 矩阵后检验连续性](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=343#L341)

### L345 measurePreserving_floor_block_mulVec

$s\in H_l$ 固定较早层列。在该分块顺序下其矩阵块三角，早层块为恒等，故余块行列式等于 $\det s$。$s$ 保 Hermitian 形式，因此 $\det s\,\overline{\det s}=1$，其局部模数为 $1$。余块的线性作用遂保持体积。 [Lean 源码 · 比较余块和全矩阵的行列式](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=349#L345)

### L351 ae_mem_floorUnipotent

有双曲对时，参数化的每一个 Heisenberg 元都在可测子群 $\mathcal N_l$ 中，故推前测度几乎处处在该群。另一方面点质量也落在 $\mathcal N_l$ 的单位元上。 [Lean 源码 · 根据推前和点质量验证支撑](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=354#L351)

### L356 heisenbergMeasure_mconv_dirac

给定 $s\in\mathcal N_l$。对双曲层，将 $s$ 写为 $\nu_l(v_0,\beta_0)$。用 Heisenberg 群乘法，左右乘 $s$ 都把向量参数平移 $v_0$，将中心参数平移一个对每个固定向量参数确定的斜元。先用斜元 Haar 的平移不变性，再用向量体积的平移不变性，故两种乘法都保持 $\eta_l$。在 $l\ge\varrho$ 时 $\mathcal N_l$ 只含单位元，结论也成立。 [Lean 源码 · 按中心坐标和向量坐标先后平移](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=364#L356)

### L366 dirac_mconv_heisenbergMeasure_comm

设 $s\in H_{l+1}$。其共轭在 Heisenberg 坐标中为 $(v,\beta)\mapsto(sv,\beta)$。余块作用保体积，斜中心保持，因此 $\eta_l$ 在该共轭下保持。这等价于 $\delta_s*\eta_l=\eta_l*\delta_s$。单位点质量的分支也立刻满足。 [Lean 源码 · 先改变向量坐标再用共轭公式](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=370#L366)

## 卷积与二次曲面

### L374 descConv

从 $a$ 开始取连续 $i$ 个层测度，按降序卷积为 $\sigma_{a+i-1}*\cdots*\sigma_a$。空序列用单位点质量。 [Lean 源码 · 从较低端递推定义降序卷积](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=374#L372)

### L378 ascConv

前 $j$ 个测度按升序卷积为 $\sigma_0*\cdots*\sigma_{j-1}$，空序列仍取单位点质量。加入新层时将新测度乘在右侧。 [Lean 源码 · 升序卷积的起点和递推](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=378#L376)

### L380 降序卷积的 s 有限实例

点质量有限，且两个 s 有限测度的积及乘法推前仍 s 有限。逐次加入更低的一层，得降序卷积 s 有限。 [Lean 源码 · 按卷积长度归纳](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source#L380)

### L382 升序卷积的 s 有限实例

从有限的单位点质量开始，每次在右侧卷积一个 s 有限测度。由积测度和推前保持此性质，归纳得所求。 [Lean 源码 · 按升序定义逐层添加](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source#L382)

### L386 lintegral_mconv_dirac

右侧第二变量用 $\delta_s$，所以卷积是 $\mu$ 经 $x\mapsto xs$ 的推前。右平移是可测同构，对非负函数用推前积分公式得到 $\int f(xs)\,d\mu(x)$。 [Lean 源码 · 右平移的推前积分](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=387#L386)

### L389 lintegral_dirac_mconv

左侧第一变量用 $\delta_s$，所以卷积是 $\mu$ 经 $x\mapsto sx$ 的推前，相应积分为 $\int f(sx)\,d\mu(x)$。 [Lean 源码 · 左平移的推前积分](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=390#L389)

### L392 lintegral_eq_of_dirac_mconv_eq

若 $\delta_s*\mu=\mu*\delta_t$，在等式两边积分测试函数 $y\mapsto f(s^{-1}y)$。左边化成 $\int f\,d\mu$，右边化成 $\int f(s^{-1}xt)\,d\mu(x)$。 [Lean 源码 · 对同一测度积分并展开两种平移](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=394#L392)

### L396 lintegral_mconv_symm

先把卷积下的积分写成积测度下的 $f(xy)$，再用 Tonelli 交换积分次序，得到先积 $x$、再积 $y$ 的公式。 [Lean 源码 · 换序而保持群乘法的顺序](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=397#L396)

### L399 mconv_apply_eq_lintegral

对可测集 $Y$，卷积给出的质量是乘法映射原像在积测度下的质量。按 $y$ 切片，原像的 $x$ 截面为 $\{x:xy\in Y\}$。由积测度的切片公式，积分各截面的 $\mu$ 质量即可。 [Lean 源码 · 计算乘法原像的积测度](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=400#L399)

### L403 ae_mem_mconv

若 $\mu,\nu$ 几乎处处在可测子群 $S$ 中，则积测度几乎处处在 $S\times S$。其乘积仍在 $S$，故乘法推前的卷积几乎处处也在 $S$。 [Lean 源码 · 由积测度的零补集转到推前](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=405#L402)

### L407 mconv_comm_of_ae

对任意非负可测测试函数，将两个卷积的积分都写成以 $\mu$ 为外层的迭代积分。内层差别只在固定 $s$ 左乘还是右乘 $\nu$ 的变量。题设几乎处处保证这两个点质量卷积相等，故外积分也相等，推出测度相等。 [Lean 源码 · 按点质量的交换律比较两个卷积](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=410#L407)

### L412 descConv_add

总长 $i+j$ 的降序卷积中，较高 $j$ 个因子在左，较低 $i$ 个因子在右。从较低端按长度归纳，用卷积结合律将新增的最低层并入右段。空段由 $\delta_1$ 处理。 [Lean 源码 · 在指定长度处分开两段卷积](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=413#L412)

### L415 descConv_succ

在上一条令起点为零、较高段长度为一。只有最高层 $\sigma_i$ 留在左侧，右侧为前 $i$ 层的降序卷积。 [Lean 源码 · 单独取出最高一层](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=416#L415)

### L419 exists_ne_zero_of_ae

若 $p$ 几乎处处成立，且每个满足 $p$ 的点都有 $f=0$，则 $f$ 几乎处处为零，其非负积分为零。逆否得到非零积分时有一点同时满足 $p$ 且 $f\ne0$。 [Lean 源码 · 用几乎处处等于零取逆否](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=420#L418)

### L424 HyperbolicBasis.floorQuadric

在第 $b$ 层基的标准 Gram 坐标中，取 Hermitian 平方值为 $h(f_{b+1},f_{b+1})$ 的平坦二次曲面测度，再沿层基矩阵推前。参数 $\beta$ 也可以另取任意斜元，对应平方值 $\delta^{-1}\beta$。 [平坦二次曲面测度](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean#l123-placequadricmeasure) · [Lean 源码 · 用层基推前标准二次曲面](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=426#L422)

### L428 HyperbolicBasis.isDisintegration_floorVolume

标准平坦二次曲面测度按 Hermitian 平方值分解标准体积。层基的 Gram 恒等式使该分解在推前后沿原 Hermitian 形式的对应平方值，体积推前则正好是 $\operatorname{floorVolume}(b)$。因此这组推前测度给层体积的连续分解。 [标准分解的引理](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean#l210-placeisdisintegration_quadricmeasure) · [Lean 源码 · 将分解与层体积一起推前](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=432#L428)

### L434 exists_factor_orbitPoint

设 $\Phi$ 可测，并在 $Q_{b+1}\cap H_b$ 下左不变。若 $\sigma,\tau\in H_b$ 具有同一轨道点，则 $\sigma\tau^{-1}$ 在该稳定子中，因此 $\Phi(\sigma)=\Phi(\tau)$。所以 $\Phi$ 在 $H_b$ 上经轨道图分解为一个函数。$H_b$ 是群中的可测子空间，轨道图连续，目标为非空标准 Borel 空间。由可测分解引理，可选择一个定义在整个向量空间上的可测函数给出该分解。 [同一轨道点的稳定子](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean#l114-inv_mul_mem_of_orbitpoint_eq) · [Lean 源码 · 将纤维上的常值函数写为可测复合](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=440#L434)

### L442 ae_descConv_mem

若每层测度 $\sigma_l$ 几乎处处落在 $H_l$，则从 $l$ 开始的更高层都几乎处处落在 $H_l$，因为 $H_{l'}\subseteq H_l$。逐次用子群支撑在卷积下保持，得到降序卷积同样几乎处处在 $H_l$。 [Lean 源码 · 用层群的包含关系递推支撑](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=443#L442)

### L447 ascConv_heisenbergMeasure_dirac_comm

对于 $s\in H_j$，每个 $a<j$ 都满足 $s\in H_{a+1}$，故 $\delta_s$ 与 $\eta_a$ 交换。由卷积结合律，依次将点质量穿过所有因子，即与 $\eta_{<j}$ 交换。 [Lean 源码 · 将单层交换律逐层相乘](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=449#L447)

### L451 ascConv_heisenbergMeasure_succ

按定义 $\eta_{<j+1}=\eta_{<j}*\eta_j$。$\eta_j$ 几乎处处落在 $\mathcal N_j\subseteq H_j$，其任一这样的点质量都与 $\eta_{<j}$ 交换。对 $\eta_j$ 积分这些点质量的等式，使新层因子也可放在左侧。 [Lean 源码 · 由几乎处处的点交换得卷积交换](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=453#L451)

### L455 ascConv_heisenbergMeasure_invariant

对 $\mathcal N_{<j}$ 用幺幂层归纳。起点为单位元。递推中 $s=n\nu$，其中 $n\in\mathcal N_j$，$\nu\in\mathcal N_{<j}$。$\eta_{<j+1}$ 可写成 $\eta_j*\eta_{<j}$，也可交换两因子。把要平移的因子放在相应边，由单层 Haar 不变性吸收 $n$，由归纳的平移不变性吸收 $\nu$。因此左右平移 $s$ 都保持卷积。 [Lean 源码 · 在两种卷积顺序中吸收平移元](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=458#L455)

### L460 ae_ascConv_mem_unipotentBelow

空卷积支撑在单位元。若旧卷积几乎处处落在 $\mathcal N_{<j}$，它也落在 $\mathcal N_{<j+1}$，而新增 $\eta_j$ 支撑在 $\mathcal N_j\subseteq\mathcal N_{<j+1}$。由子群支撑的卷积引理得新卷积同样满足。 [Lean 源码 · 每次加入一个幺幂层的支撑](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=462#L460)

## 局部 Plancherel 界

### L466 Place.plancherel_inequality

设 $\eta$ 为单位、$f$ 可测可积，$D=|\iota|$。记 $F_\eta(v)=\int \psi(\eta\bar v\cdot w)f(w)\,dw$。取局部位数据给出的连续可积非负核 $G$，其 $G(0)=1$，且 $\widehat G(z)=\int G(v)\psi(\bar v z)\,dv$ 满足 $\int|\widehat G|\le c$。对单位 $u$，先估计截断积分

$$
I_u=\int |F_\eta(v)|^2\prod_{i\in\iota}G(\bar u v_i)\,dv .
$$

因 $G$ 在零点连续且取一，$u$ 沿单位趋于零时，截断权逐点趋于一。局部位假设几乎每个标量都是单位，因此单位在零附近稠密。对这一族截断积分用 Fatou，未截断积分至多这些统一上界。 [局部位中的 Fourier 核假设](/proof/notes?file=src%2FLib%2FGeneral%2FMeasure%2FPlace.lean#l21-place) · [Lean 源码 · 用趋向零的单位移去截断](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=473#L464)

对 $I_u$ 取 $v'=\bar u v$，产生 $\operatorname{md}(u)^{-D}$，频率变为 $\eta/u$。展开平方模，以 $x,y$ 表示两份 $f$ 的变量。被积函数的模由 $\prod_iG(v'_i)|f(x)||f(y)|$ 控制而可积，可交换积分。先对 $v'$ 积分，按坐标得到 $\prod_i\widehat G((\eta/u)(y_i-x_i))$。于是

$$
I_u\le \operatorname{md}(u)^{-D}
\int \left(\prod_i|\widehat G((\eta/u)z_i)|\right)
\left(\int |f(x)f(x+z)|\,dx\right)\,dz .
$$

这里用了保持积体积的换元 $z=y-x$。对内积分用 Cauchy–Schwarz 和体积的平移不变性，得到上界 $\int|f|^2$。外层按坐标换元后至多 $(c/\operatorname{md}(\eta/u))^D$。乘回 $\operatorname{md}(u)^{-D}$，得到与 $u$ 无关的 $(c/\operatorname{md}\eta)^D\int|f|^2$。再用上述 Fatou 步骤即得结论。 [Lean 源码 · 展开绝对平方、换元及 Cauchy–Schwarz](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=495#L473)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=495#L466)

### L499 measurePreserving_shuffle_coords

把两组复合坐标先写成各自的积，再将三个有限坐标组 $x,w,y$ 合并为不交并上的坐标。对任意非负可测函数，积测度公式和换序把两种写法的积分化为同一个逐坐标积分，最后的 $\zeta$ 因子保持原样。因此该重排保测度。 [Lean 源码 · 以测试函数积分比较两个积测度](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=502#L497)

## 大 Bruhat 胞腔

### L517 Filling.exists_big_cell_decomp

设 $\gamma$ 的标架 Gram 矩阵所有前导主子式非零。按 $j$ 构造

$$
\gamma=u^{-1}w_{p,j}\sigma u',
\qquad u,u'\in\mathcal U,\quad \sigma\in H_j .
$$

在 $j=0$ 取两个幺幂元为 $1$，$\sigma=\gamma$。到 $j$ 后，双侧幺幂作用保持所有前导主子式。前 $j$ 个已处理的标架项处于 Weyl 对角位置，$\sigma\in H_j$ 固定相应双曲对。因此在扩充到 $j+1$ 的主块时，新增列中前 $j$ 个元素为零，对角元素为 $x=\sigma_{e_j^*,e_j}$。若 $x=0$，该主子式为零，矛盾。故 $x$ 是单位。 [双侧平移保持主子式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FEichlerMaps.lean#l34-fillingleadingminor_framegram_besselu_mul) · [Lean 源码 · 非零主子式给本步主元](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=525#L511)

向量 $x^{-1}\sigma e_j$ 的对偶坐标为 $1$，故取 $\nu\in\mathcal N_j$ 使它等于 $\nu e_j^*$。于是 $g=\nu w_j(x)$ 与 $\sigma$ 在 $e_j$ 上取相同值，$\sigma^{-1}g\in Q_{j+1}\cap H_j$。对这个相对元用对偶列匹配引理，取 $\nu'\in\mathcal N_j$ 使 $\sigma' = g^{-1}\sigma\nu'\in H_{j+1}$。因此

$$
\sigma=\nu w_j(x)\sigma'(\nu')^{-1}.
$$

前 $j$ 层 Weyl 元与 $\nu$ 及 $w_j(x)$ 交换。将 $\nu,(\nu')^{-1}$ 合入左右幺幂元，并将 $x$ 添到 Weyl 参数列中，得 $j+1$ 的分解。取 $j=\varrho$ 完成。 [匹配新层的对偶列](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean#l161-exists_heisenbergelem_mem_floorgroup) · [Lean 源码 · 将主元添入 Weyl 部分并吸收幺幂因子](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=533#L526)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=533#L517)

### L537 Filling.coe_weylElem_mul

若 $\sigma\in H_\varrho$，它在双曲对的普通列和对偶列上为单位，剩余块是它在 $X_0\oplus Az$ 上的作用。左乘 $w_{p,\varrho}$ 将每个普通列送到 $p_a e_a^*$，将每个对偶列送到 $\overline{p_a}^{-1}e_a$，在中间块的行上保持 $\sigma$ 的作用。逐列即得给定分块矩阵。 [Lean 源码 · 展开两类双曲列与中间块](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=539#L537)

### L541 Filling.frameGram_weylElem_mul

在所得分块矩阵中，用标架向量作 Hermitian 配对。普通双曲标架之间只有相应对角项 $h(e_a,p_a e_a^*)=p_a$。它们与最后的 $z$ 项没有交叉项，而最后对角值保持为 $\sigma$ 的 $h(z,\sigma z)$。故整个标架 Gram 矩阵为指定的对角矩阵。 [Lean 源码 · 从分块矩阵取标架配对](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=543#L541)

### L545 Filling.big_cell_unique

固定 $\sigma\in H_\varrho$。比较两个大胞腔表示，用一侧的两个幺幂元归一化，可写成

$$
u\,w_q\sigma=w_p\sigma\,u',
\qquad u,u'\in\mathcal U .
$$

对每个 $e_b$ 读列。左边为 $q_b u e_b^*$。右边为 $p_b e_b^*$ 加较早的 $e_a^*$ 的线性组合，因为 $u'$ 在标架上是上单位三角。$u e_b^*$ 的第 $e_b^*$ 项为 $1$，而较早的 $e_a^*$ 的级数更大，单位三角条件使这些项为零。比较各项得 $p_b=q_b$ 且 $u e_b^*=e_b^*$。 [Lean 源码 · 用双曲列比较参数并固定对偶标架](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=552#L545)

对偶标架的固定条件使 Bessel 幺幂元 $u=1$。两组参数相等后 Weyl 元相同，从归一化等式消去它和 $\sigma$，又得 $u'=1$。所以原来两对幺幂因子逐项相等。 [固定对偶列的幺幂元为单位](/proof/notes?file=src%2FLib%2FAdelic%2FWitt%2FFrameAction.lean#l174-eq_one_of_mem_besselu_of_fix) · [Lean 源码 · 消去 Weyl 元及剩余因子](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=554#L553)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FBigCell.lean&view=source&end=554#L545)
