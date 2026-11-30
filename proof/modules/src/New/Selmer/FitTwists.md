# 控制提升分母所用的形式、Hecke 算子与扭转族

## Hecke 伴随与测试形式

### L19 LevelPlaces.LevelForm.innerAt_heckePolyOnForms

对复域自同构 $\sigma$，用 $\langle\, ,\,\rangle_\sigma$ 表示相应的类和配对。假设 $w$ 分裂，且 $w$ 与共轭位点 $\overline w$ 均在所用层之外。球形双陪集算子在平移不变配对中的伴随位于共轭位点，所以 $T_{w,i}$ 的伴随是 $T_{\overline w,i}$。Hecke 多项式算子是这些算子的和，系数为 $(-X)^i q^{\binom i2}$。移到配对另一边时，系数相应地取 $\sigma^{-1}\overline{\sigma(\,\cdot\,)}$，而 $q$ 是整数。故

$$
\langle H_w(X)x,y\rangle_\sigma
=\langle x,H_{\overline w}(\sigma^{-1}(\overline{\sigma(X)}))y\rangle_\sigma.
$$

[Lean 源码 · 将平移不变配对用于 Hecke 伴随](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=24#L16) · [一般球形伴随公式](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean#l232-heckepolyop_adjoint)

### L35 AuxPair.groupAlgAction

将选定位点的有限群表示 $g\mapsto\pi(g)$ 线性延拓到群代数。对 $a=\sum_g a_g[g]$，它在目标形式上的作用是 $\sum_g a_g\pi(g)$。 [Lean 源码 · 群代数作用](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=35#L33)

### L39 AuxPair.IsTested

给定群代数元素 $e_0$ 和子空间 $Z$。对每个允许的层外分裂位点 $w$，取 Hecke 测试值 $X_w=O.\mathrm{testValue}(w)$。形式 $y$ 通过测试，指它正交于 $\operatorname{im}(e_0)\cap\ker H_w(X_w)\cap Z$。允许的位点避开选定位点、扭转位点和它们的共轭。 [Lean 源码 · 正交测试条件](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=40#L37)

### L44 AuxPair.IsTestForm

秩一论证的测试形式 $\Xi$ 在 $\ell$ 上的每个复域嵌入处都整，并且对每处取标签 $X-1$ 所得的 $e_0$ 及 $Z=\ker\theta$ 通过上面的正交测试。 [Lean 源码 · 秩一测试形式](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=45#L42)

### L50 DenominatorLe

设 $\dim_{\mathbb C} Z=d$，$r$ 是来源空间的秩。取任意两个各含 $d$ 个形式的族，左族 $y_a$ 在 $\ell$ 的所有嵌入下整，右族 $y'_b$ 在指定嵌入 $\iota$ 下整，且通过关于 $e_0$ 与 $Z^\perp$ 的正交测试。子空间的分母参数至多为 $\beta$，指每对这样的族都满足

$$
\left|\iota\left(\det(\langle y_a,\operatorname{pr}_Z y'_b\rangle)_{a,b}\right)\right|_\ell
\le \exp(dr\beta).
$$

[Lean 源码 · 投影配对的行列式范数界](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=53#L47)

### L59 AuxPair.isOfFinOrder_prod_psi_det

每个 $g_i$ 的行列式属于有限剩余域的单位群。它经角色 $\psi_i$ 的像仍有有限阶。有限多个这样的复数相乘仍有有限阶，所以 $\prod_i\psi_i(\det g_i)$ 是单位根。 [Lean 源码 · 有限阶元素对乘积封闭](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=61#L59)

### L66 AuxPair.innerAt_formAction

有限群元 $g$ 的作用由阿代尔平移和行列式特征标决定的标量组成。平移保持光滑形式的配对。该标量是单位根，故在每个 $\sigma$ 下仍有绝对值 $1$。合用两点得到 $\langle gx,gy\rangle_\sigma=\langle x,y\rangle_\sigma$。 [光滑配对的平移不变性](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FSmoothFormPairing.lean#l58-smoothpairing_formtranslation) · [Lean 源码 · 平移不变与单位根抵消](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=70#L63)

### L72 AuxPair.range_groupAlgAction_mem_invtSubmodule

若 $F$ 与每个群元作用交换，它也与任何群代数作用 $A$ 交换，因为后者是有限线性组合。对 $y=Ax$，有 $Fy=AFx$，所以 $\operatorname{im}A$ 在 $F$ 下稳定。 [Lean 源码 · 按群代数系数逐项交换](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=74#L72)

### L78 AuxPair.heckePolyOnForms_comm

把 $H_w(X)H_u(Y)$ 展开成基本球形 Hecke 算子复合的双重和。因为两个位点都在所用层之外，参与的形式在相应位点球形，基本算子在这些形式上两两交换。标量相乘也交换，所以调换求和次序得到 $H_u(Y)H_w(X)$。这些算子都保持原来的形式空间，故限制后仍交换。 [基本分裂 Hecke 算子的交换性](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean#l93-heckesplit_comm) · [Lean 源码 · 基本算子的交换性与双重和](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=82#L76)

### L86 AuxPair.innerAt_groupAlgAction

中心投影 $e_0$ 是有限群代数里由特征标给出的幂等元的和。对每个 $\sigma$，逆群元对应的系数在施 $\sigma$ 后等于原群元对应系数的共轭。再用群作用对 $\langle\, ,\,\rangle_\sigma$ 的不变性，把每个群元作用移到配对对侧，即得 $\langle e_0x,y\rangle_\sigma=\langle x,e_0y\rangle_\sigma$。 [中心投影对不变配对的自伴性](/proof/notes?file=src%2FLib%2FGeneral%2FGroups%2FCentralConvolution.lean#l14-iscentralprojself_adjoint) · [Lean 源码 · 酉作用下中心投影自伴](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=88#L84)

### L96 AuxPair.normSqAt_starProjection_le

令 $e$ 为中心投影，$H=H_w(X_w)$，且 $Z'\subseteq\operatorname{im}e\cap\ker H$。对每个 $\sigma$，由伴随公式和 Hecke 交换性，$H$ 与其 $\sigma$ 伴随 $H^{\dagger_\sigma}$ 交换。若 $Hz=0$，便有

$$
\|H^{\dagger_\sigma}z\|_\sigma^2
=\operatorname{Re}\sigma(\langle z,HH^{\dagger_\sigma}z\rangle_\sigma)
=\operatorname{Re}\sigma(\langle z,H^{\dagger_\sigma}Hz\rangle_\sigma)=0.
$$

反向同理，故伴随与 $H$ 的核相同。由于 $e$ 也自伴，$K=\ker e+\operatorname{im}H$ 与 $\operatorname{im}e\cap\ker H$ 正交，这对每个 $\sigma$ 都成立。在通常内积下，$\ker e$ 的正交补是 $\operatorname{im}e$，$\operatorname{im}H$ 的正交补是 $H$ 的伴随的核，因此 $K^\perp=\operatorname{im}e\cap\ker H$。 [Lean 源码 · 伴随与核的比较](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=108#L96)

测试条件给 $y\perp K^\perp\cap(Z')^\perp$。层空间有限维，可以取双重正交补，得 $y=z+x$，其中 $z\in Z'$、$x\in K$。$K$ 对 $Z'$ 在每个 $\sigma$ 下都正交，所以 $z$ 是通常内积的正交投影，且对任意 $\sigma$ 有 $\|y\|_\sigma^2=\|z\|_\sigma^2+\|x\|_\sigma^2$。第二项非负，得所求界。 [层形式空间的有限维性](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FLevelForms.lean#l134-levelplaces%E7%B1%BB%E5%9E%8B%E7%B1%BB%E5%AE%9E%E4%BE%8B-l134) · [Lean 源码 · 分解与各共轭范数的正交相加](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=112#L99)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=112#L96)

## 层外 Hecke 代数

### L117 Data.IsSplitOffLevel

位点 $w$ 必须分裂，且 $w,\overline w$ 都不在指定素数之上的选定集合内。 [Lean 源码 · 层外分裂条件](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=117#L116)

### L122 Data.heckeAlgebra

一个元素是对各个空间 $V$ 的主层形式分别给出的线性算子族，并且整个族由同一个阿代尔群代数元素实现。该群代数只用在选定位点分量为 $1$ 的群元。实现与加法、乘法、标量作用相容，因此这些算子族组成 $\mathbb C$ 子代数。 [Lean 源码 · 共同实现及子代数条件](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=127#L119)

### L131 Data.heckeOperator

对 $x=(w,j)$，若 $w$ 层外分裂，则使用 $T_{w,j}$ 在各个主层形式空间上的限制。其原始球形双陪集只支撑在层外的 $w,\overline w$，从正则表示上的同一群代数元素得到各空间的算子，而且保持主层。其他位点令这一族算子为零。 [Lean 源码 · 局部双陪集给全局算子族](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=136#L129)

### L140 Data.eigenPart

系统 $p$ 的子空间是各个 $(w,j)$ 的 $p(w,j)$ 本征空间的交。也就是同时满足 $T_xy=p(x)y$ 的主层形式，其中 $T_x$ 取自上一条的算子族。 [Lean 源码 · 同时本征子空间](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=140#L138)

### L145 Data.isSphericalWith_of_mem_eigenPart

层外位点的极大紧子群包含在主层群内，所以主层形式在这里球形。若 $y$ 属于 $p$ 部分，每个基本球形算子在 $y$ 上按 $p(w,j)$ 作用。代入 Hecke 多项式的线性组合，得到其在 $y$ 上的标量 $\sum_j(-X)^jq^{\binom j2}p(w,j)$。 [Lean 源码 · 层包含及本征值代入](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=148#L142)

### L152 Data.occurringLabels

在选定位点 $x$，本原标签 $c$ 出现在系统 $p$ 中，指它的次数是 $\#D.\mathrm{RowIndex}$，并且仅在该位点施加的标签幂等元在 $p$ 本征空间上有非零像。 [Lean 源码 · 判定标签出现的非零见证](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=153#L150)

### L155 Data.dvd_card_resField_sub_one

取选定位点 $x$，分裂性识别其剩余域大小 $q$ 与相应的指定素数 $g_i$。数据的同余条件给 $M_\omega^2\mid g_i-1$。因为 $3\mid N_0$，又有 $9\mid M_\omega^2$，故 $9\mid q-1$。指定素数的尺度下界也给 $M_\omega+1<q$。 [Lean 源码 · 剩余域大小、同余和尺度](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=158#L155)

### L162 Data.exists_hecke_proj_eigenPart

给定目标系统 $q$ 和有限个待消去系统。起初用恒等算子。逐个加入系统 $d\ne q$ 时，取一个指标 $x$ 使 $d(x)\ne q(x)$，再将已有算子 $B$ 乘上

$$
\frac{d(x)I-T_x}{d(x)-q(x)}.
$$

这个因子在 $q$ 部分恒等，在 $d$ 部分为零，且在其他每个系统上按标量作用，所以之前消去的部分仍为零。若加入的系统本身为 $q$，沿用已有算子即可。此构造在共同 Hecke 代数里进行，因而一个算子同时适用于所有 $V$。 [Lean 源码 · 对待消去系统作有限归纳](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=167#L160)

### L169 Data.commute_heckeAlgebra_principalRep

Hecke 算子的共同实现只含在选定位点平凡的平移。选定有限群作用通过支撑在这些位点的提升实现。两种平移逐项交换，再按双方群代数系数取和，得到两个算子交换。 [Lean 源码 · 支撑条件使两种作用交换](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=173#L169)

### L177 Data.heckeOnGood

良形式是良标签投影 $e_0$ 的像。每个 Hecke 元素与 $e_0$ 交换，所以保持此像，限制后便作用于良形式。限制保恒等和复合，给所述幺半群同态。 [Lean 源码 · 将算子限制到良形式](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=179#L175)

### L181 Data.principalRep_mem_eigenPart

若 $T_xy=p(x)y$，且 $A$ 是任意选定有限群代数作用，则交换性给 $T_x(Ay)=A(T_xy)=p(x)Ay$。对每个 $x$ 成立，故 $Ay$ 仍在 $p$ 本征空间。 [Lean 源码 · 逐算子保留本征值](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=183#L181)

### L187 Data.finite_eigenPart

不同系统的同时本征空间组成独立族。确切地说，给定有限个不同系统和其中一个目标系统 $q$，若取各系统中的向量相加为零，L162 的算子从这个和中取出 $q$ 部分的向量。因此每个向量都为零。与 $N$ 分别取交后仍独立。有限维空间中独立的非零子空间至多有总维数那么多个，故在 $N$ 中出现的系统只有有限个。 [Lean 源码 · 独立子空间的有限性](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=188#L185)

### L192 Data.iSup_eigenPart

在有限维主层形式空间上，各个层外分裂位点的球形算子交换，且伴随仍在同族内，因为共轭位点也层外分裂。由酉表示下的球形谱分解，存在一组张成原空间的共同本征向量。每个这样的向量给一个本征值系统 $p$。把其余指标的值补零，便得到属于 $\operatorname{eigenPart}(p)$ 的向量，因为其余指标对应零算子。故所有这些本征空间的和为全空间。 [酉表示下的球形谱分解](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean#l106-isunitaryle_span_hecke_eigenvectors) · [Lean 源码 · 球形谱分解与补全系统](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=197#L190)

## Theta 降阶与好扭转

### L205 AuxPair.theta_mul_eq_theta_formAction

设 $k$ 保持来源空间标准格，且在选定位点的约化为 $s$。将 $\theta$ 写成交换两侧后对 Weil 核的提升，再用核的同变性把来源端 $gk$ 的平移移到被积分的目标形式上。有限 Weil 表示在标准格上的公式表明，移来的作用只通过约化 $s$，其中的行列式角色权重正是 $\operatorname{formAction}$ 的权重。把这一作用代回类和并整理角色因子，得 $(\theta\Xi)(gk)=(\theta(s\Xi))(g)$。 [Lean 源码 · 交换 Weil 核并移入平移](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=212#L203)

### L216 Data.exists_theta_to_principalForms

在 $j$ 属于提升指标时，参数相容与核的提升公式保证 $\theta_j\Xi$ 具有 $W_j$ 所需的自守类型。主层群的元素约化为 $1$，对上一个同变式取 $s=1$ 便得主层不变性。所以 $\theta_j$ 的值域可限制为 $W_j$ 上的主层形式。若 $j$ 不是提升指标，命题对映射取值的要求为空，可取零映射。 [Lean 源码 · 核对自守类型与主层不变性](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=222#L214) · [主层同变式](#l205-auxpairtheta_mul_eq_theta_formaction)

### L226 Data.auxLift

固定上一步得到的 $\theta_j$，取其关于形式空间内积的伴随 $\theta_j^*$。它把 $W_j$ 上的主层形式送到辅助对的目标形式。 [Lean 源码 · 伴随提升](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=227#L224)

### L231 Data.RankOneIndex

目标秩 $2z$ 的指标取四块不交并，大小为 $12,4,4,2z-20$，最后一块用自然数截断差。若 $z\ge10$，四块相加恰为 $2z$。 [Lean 源码 · 目标指标的四块](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=231#L229)

### L237 Data.goodLift

先将 $W_j$ 上的良形式包含到主层形式空间，再应用 $\theta_j^*$。这个限制的像就是良形式经过辅助提升后得到的子空间。 [Lean 源码 · 将伴随提升限制到良形式](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=237#L235)

### L241 Data.Pair.IsRamified

分歧对要求其角色的温和部分 $\psi_w$ 恰在选定位点非平凡。 [Lean 源码 · 分歧对](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=241#L239)

### L245 Data.Pair.IsRankOne

第 $j$ 步的秩一对要求适配目标指标 $\operatorname{RankOneIndex}(z)$ 且 $D.m<z\le D.r$。$j$ 是提升指标，温和部分为 $\omega^j$。若角色在无穷位点的权为 $-c_v$，则要求 $D.w_j(v)+D.r-D.t\le c_v\le D.w_j(v)$。 [Lean 源码 · 秩一对的指标、温和部分和权界](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=247#L243)

### L250 Data.B₀

分母预算取 $B_0=D.\mathrm{budget}/(D.mD.k)$，其中总预算 $D.\mathrm{budget}=D.fD.a(\log D.b)^3$。 [Lean 源码 · 分摊后的预算](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=250#L249) · [总预算](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l143-databudget)

### L256 Data.IsFitFamily

对每个 $\ell$ 进嵌入 $\iota$ 选一个可取所需各次幂的扭转 $\vartheta_\iota$，其层范数与 $\ell$ 互素。对每个提升步 $j$，可选一组局部分母参数 $\gamma_\ell$，在任意有限素数集上合计至多 $B_0$。对每个 $\iota$，用该素数的参数在扭转 $\vartheta_\iota^j$ 下同时控制良提升的像和第 $j$ 步所有秩一提升直线的 $\operatorname{DenominatorLe}$。良提升用良标签幂等元 $e_0$，秩一线用各处标签 $X-1$ 的幂等元。最后，对每个分歧对和每个符号 $s$，相应的扭转 $L$ 值逆比族的高度至多 $D.x^{999}$。 [Lean 源码 · 合适扭转族的三个条件](/?file=src%2FNew%2FSelmer%2FFitTwists.lean&view=source&end=263#L252) · [构造合适扭转族的证明](/proof/notes?file=src%2FNew%2FSelmer%2FFitTwistsExist.lean#l24-exists_isfitfamily)
