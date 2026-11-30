# 阶梯子式的全纯性与模层 Weil 数据

先将各无穷位的联合最高权多项式变成全纯 Fock 向量，再说明有限剩余矩阵上的函数如何给出 Weil 数据。最后构造具有显式权重的阶梯子式积。 [数学证明 · 联合最高权系数的全纯延拓](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicExtension.lean#l99-hcparamiskhighestisholofweight_coeffmap)

有限数据的构造可继续查看模层约化和本原字符。 [数学证明 · 模层约化、真空数据与字符](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean) · [数学证明 · 模层左逆如何推出核的快速衰减](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FModularDataDecay.lean#l59-pairtheta_moddatum_decay)

### L28 traceChar

在模 $\mathfrak m$ 的剩余环上，固定矩阵 $u$。将另一矩阵 $y$ 送到 $\operatorname{tr}(yu)$，再应用所选本原加性字符。因为迹与矩阵乘以固定因子都是可加的，结果是 $y$ 的加性字符。 [Lean 源码 · 定义矩阵迹配对的有限字符](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=29#L26)

### L42 holomorphicData

向量 $v$ 属于权重 $u$ 的全纯数据，若对每个连续线性泛函 $\ell$，实源群上的系数 $x\mapsto\ell(\Omega_{\gamma,e}(x,1)v)$ 都是次序 $o$、权重 $u$ 的全纯函数。 [Lean 源码 · 用所有连续系数定义全纯向量](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=43#L38)

### L47 IsAdelicHol

阿代尔函数 $F$ 满足所给全纯权重，若固定任意阿代尔基点 $g$ 后，函数 $h\mapsto F(g(h,1))$ 在无穷群上具有该全纯权重。 [Lean 源码 · 对每个基点检查无穷右平移的权重](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=47#L45)

### L53 rapidOfLevel

定义为快速衰减自守函数空间与有限主层 $K(a)$ 的右不变子空间之交。成员同时满足自守性、快速衰减以及该层的不变性。 [Lean 源码 · 取快速衰减与主层不变性的交](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=54#L51)

### L57 prod_mem_holomorphicData

设目标空间全正，各无穷位的 $P_\tau$ 均为标准双对偶的联合调和最高向量，源侧权重为 $u_\tau$。把各位变量重命名为带 $\tau$ 的变量，再相乘成 $Q$。每次重命名按单射进行，保持非零性。多项式环是整环，故 $Q\ne0$。 [Lean 源码 · 经变量嵌入合成各位的非零多项式](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=62#L56)

为应用全纯系数定理，需要源侧所有满足 $o_a<o_b$ 的上三角矩阵单位消去 $P_\tau$。若 $a,b$ 同号，假设保证 $l_a<l_b$，所以 $-l$ 的紧最高权条件正好给出该消去。若异号，正优先序使 $a$ 正、$b$ 负。交换后的振子算子此时是同一目标行上 $\partial_{r,a}\partial_{r,b}$ 的和，每项为零，由列侧逐项调和性。这就给出了全上三角最高权条件，权重仍为 $u_\tau$。 [数学证明 · 行列交换后的振子算子](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean#l111-fockdualpairswap_oscrows_e) · [Lean 源码 · 将同号最高权和异号调和性合并](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=67#L63)

各位的实表示有正确的 Lie 代数导数，故提供所需连续系数映射。$v_Q$ 等于各 $v_{P_\tau}$ 的 Fock 张量积，而无穷双对偶作用逐块作用。对全局向量取 $\ell$，等于用“先取张量积再施加 $\ell$”的连续多线性泛函读取各位系数。于是全纯系数定理给出所需全局权重。 [数学证明 · Fock 张量积及 Weil 块作用](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockTensor.lean#l192-realweil_pitensor) · [数学证明 · 实双对偶的无穷小作用](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FOscillatorPair.lean#l141-oscillatorpair_dettwist) · [Lean 源码 · 将有限多线性系数定理用于各个无穷位](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=67#L60)

[Lean 源码](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=67#L57)

### L72 mem_holomorphicData_of_highestVector

设 $f$ 将目标 Weyl 表示的共轭作用与目标 Weil 作用交织，且 $f$ 在最高向量上的像属于全纯数据。参数单射时，最高向量在目标紧群作用下是循环的，其平移张成整个有限维表示空间。最高向量由实的排列阵列求值，故在坐标共轭下保持。于是任意 $f(\xi)$ 都是 $f$ 的最高向量像在目标实 Weil 作用下的有限线性组合。

源、目标的实作用交换。因此，对目标平移后的向量读取源系数，相当于先把原泛函与目标作用复合。原向量对所有连续泛函的系数均具指定全纯权重，目标平移及有限线性组合继承该性质。 [引用引理 · 最高向量的循环性](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FWeightParameter.lean#l32-highestvector_cyclic "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 用循环性和双群交换性传播全纯数据](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=78#L69)

### L80 isAdelicHol_pairTheta

固定源基点 $g$ 和目标点 $k$。在 $g(h,1)$ 处读 theta 核，先将纯无穷右因子的作用移到 Fock 向量 $v$，即 $v\mapsto\Omega_{\gamma,e}(h,1)v$。其后积分、固定双群元 $(g,k)$ 的作用和 theta 泛函的复合，是对 Fock 空间的连续线性泛函。由 $v$ 的全纯数据条件，该系数具有指定权重。对任意 $g$ 都成立，故核具有阿代尔全纯权重。 [数学证明 · 纯无穷作用移到 Fock 因子](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairReal.lean#l97-pairweil_integrated) · [Lean 源码 · 将 theta 核的无穷截面识别为连续系数](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=84#L80)

### L89 maxOpNorm

对无穷酉元的各位矩阵算子范数取最大。这里每个矩阵范数来自有限维复 Euclidean 空间。 [Lean 源码 · 取无穷位算子范数的最大值](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=90#L86)

### L92 star_mem_rapidOfLevel

逐点取复共轭保持连续性和左有理、右主层不变性。复共轭保持绝对值，所以所有快速衰减界也保持，故 $\bar F$ 仍在同一快速衰减层空间。 [Lean 源码 · 共轭保持范数估计和层不变性](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=93#L92)

### L95 mul_sum_mem_rapidOfLevel

若每个 $F f_i$ 都属于该复子空间，则有限线性组合 $\sum_i c_i F f_i$ 也属于。逐点分配律将它识别为 $F\sum_i c_i f_i$。 [Lean 源码 · 在快速衰减层子空间内取有限线性组合](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=97#L95)

### L99 integral_mul_sum_const_mul

快速衰减、自守的 $F f_i$ 在商测度下可积。所以 $F\sum_i c_i f_i$ 的积分可逐项分配，常系数移出积分，得 $\sum_i c_i\int F f_i$。 [Lean 源码 · 用各项可积性交换有限和与积分](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=102#L99)

### L113 residueDatum_congr

若 $x,y$ 的每个选定位置坐标之差在局部极大理想中，两者在该坐标的整性等价。若有位置不整，两个剩余数据函数值都取零。全部整时，所有对应坐标有相同剩余类，代入 $f$ 后值相等。 [Lean 源码 · 先比较整性，再用差的严格估值界比较剩余类](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=117#L110)

### L119 reductionK₀_map_modulusResidue

整格稳定子先逐项模 $\mathfrak m$ 化，再送到某个整除 $\mathfrak m$ 的位置的剩余域。由于这两个取剩余类的环映射复合就是直接在该位置约化，每个矩阵项与局部约化矩阵相同。 [Lean 源码 · 在矩阵项上复合模层及局部剩余映射](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=120#L119)

### L122 liftFn_eq_residueDatum

设 $\mathfrak m$ 的支撑正好是选定的位置集。模层提升及逐位置剩余数据都要求在这些位置逐项整，其余情形取零。在整性成立时，模 $\mathfrak m$ 的矩阵再取各处剩余域，得到原有限阿代尔矩阵在各处的剩余矩阵。因此两种函数在每点的值相同。 [Lean 源码 · 展开两种提升并核对选中坐标的整性和余类](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=125#L122)

### L127 exists_modulus_places_eq

取选中有限素理想的交为 $\mathfrak m$。它是非零理想，因为有限交包含相应的非零乘积。一个素理想包含此交，当且仅当它等于其中某个选中的素理想。正向可用交包含乘积以及素性，反向直接由交的性质。选中的位置集与共轭位置集不交，故该理想和其共轭互素，满足模的条件。空选集时交为单位理想，支撑为空。 [Lean 源码 · 以有限交构造支撑恰为指定位置集的模](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=130#L127)

### L140 isSchwartzBruhat_residueDatum

由位置与其共轭不交，L127 选出模 $\mathfrak m$。L122 将逐位置的剩余数据识别为模层函数的提升。该提升为有限个整格陪集指标的线性组合，所以在选定有限位置上局部常值，并有紧支撑。 [引用引理 · 模层提升的 Schwartz–Bruhat 性质](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean#l146-%E6%A8%A1%E5%B1%82%E6%8F%90%E5%8D%87%E7%9A%84-schwartzbruhat-%E6%80%A7%E8%B4%A8) · [Lean 源码 · 先构造模，再代入剩余数据的提升表示](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=142#L140)

### L147 modDatum_vacVector

模层数据先在有限位置以提升函数 $\Psi$ 作用于阿代尔真空，再插入指定的实 Fock 向量。取该向量为实真空时，实积分与有限数据操作交换，且实真空投影固定阿代尔真空。因此所得就是在阿代尔真空上施加该有限数据操作。 [数学证明 · 无穷积分和有限数据操作交换](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNames.lean#l32-spaceintegrated_name) · [Lean 源码 · 消去真空上的无穷真空投影](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=148#L144)

### L153 exists_heis_vacElem_eq_sum_modDatum

设 $\mathfrak m=(\bar g)$ 且 $gx$ 逐项整，记 $S$ 为模的支撑、$t$ 为其有限 idèle 生成元。任何模 $\mathfrak m$ 约化为零的整有限阿代尔与 $\bar x$ 相乘仍整，因为它属于 $\bar g\widehat{\mathcal O}_E$。特别地，$u=t\bar x$ 逐项整，$(e_S-1)\bar x$ 也逐项整，因为 $e_S-1$ 在模层约化下为零。取共轭可知 $x-e_{\bar S}x$ 是整格向量。

用经半特征标修正的整格位移固定真空，再用有限 Heisenberg 乘法，得到 $U(x)e$ 等于 $U(e_{\bar S}x)e$ 乘一个 $\psi_0$ 的字符值。另一方面 $e_S t^{-1}u=e_S\bar x$，所以模层上的字符 $\Psi(r)=\psi_{\mathfrak m}(r\cdot\operatorname{red}(u))$ 所给真空数据，等于 $U(e_{\bar S}x)P^S e=U(e_{\bar S}x)e$。

最后在剩余矩阵空间把 $\Psi$ 展开为单点指标的有限和。每个系数 $\Psi(r)$ 都可用整提升写成 $\psi_0$ 的字符值。与前面的固定相位相乘，仍是某个 $\psi_0(z_r)$。利用模层数据对 $\Psi$ 的线性，得到题述的单点模层数据和。 [引用引理 · 剩余字符所给数据等于真空的有限位移](/proof/notes?file=src%2FLib%2FWeil%2FMixedModel%2FNameModulus.lean#l182-modulusname_char_eq_translate_projon) · [Lean 源码 · 去掉整格位移并展开为模层单点指标](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=166#L150)

### L170 mul_modKernel_mem_rapidOfLevel

固定目标点后，theta 核连续且左有理不变，并有适度增长界。快速衰减的 $F$ 乘它仍快速衰减，因为每个所需的衰减阶可留出核的固定增长阶。对主层 $K(N)$，有限矩阵约化为单位。核的模层变换只会改变剩余矩阵参数和行列式角色，此时剩余参数保持，角色因有限温和部分在模外平凡且层内约化为单位，也取值 $1$。因此核保持该右层，$F$ 乘核仍在同一快速衰减层空间。 [引用引理 · 核在有限整群下的模层变换](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean#l74-modkernel_mul_kf_left) · [Lean 源码 · 同时验证主层、快速衰减和自守条件](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=179#L170)

### L183 staircaseWeight

设目标维数为 $n$，源列 $c$ 的签名为 $s_c$、同号序号为 $o_c$。其初始真空权重是 $\gamma+n\mathbf1_{s_c=-1}$。每份签名 $s_c$、高度 $j>o_c$ 的子式使这一列的交换侧权重再增加 $-s_c$，所以

$$
\operatorname{wt}(c)=\gamma+n\mathbf1_{s_c=-1}
-s_c\sum_{o_c<j<n}k(s_c,j).
$$

[Lean 源码 · 用交换侧真空权重和出现次数定义阶梯权重](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=184#L181)

### L191 staircase_harmonic_highest

设目标行参数 $l'$ 与源列参数 $l$ 均单射。源列在每个签名内的序号 $o_c$ 正是按 $s_c l_c$ 降序的名次。对符号 $\eta$ 和每个高度 $p$，构造 $k(\eta,p)$ 层。每层取按 $\eta l'_a$ 降序的前 $p$ 行，并取签名为 $\eta$、同号序号小于 $p$ 的前 $p$ 列。非零层所需的列数由给定的高度限制保证，且两个列表都无重复。 [Lean 源码 · 从参数的降序位置选出每层的行和列](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=208#L188)

两套相反符号的行顺序互逆。若一个正层和一个负层共享行，则二者高度和大于 $n$，与两层拷贝数均非零及相容条件矛盾。因此共享行的层只使用同一列签名。交换后，共享列的层所用行本来全正，签名条件也成立。层的闭合分别来自前 $p$ 行和前 $p$ 同号列都是对应顺序的初段。

行 $a$ 在高度 $p$ 的层出现，当且仅当它在 $\eta l'$ 的降序位置小于 $p$，每次贡献 $\eta$。相应行权重由所给等式 $h_w$ 确定。列的出现次数相同地按 $o_c<p$ 计数，交换侧的变量符号为 $-s_c$，给出 L183。于是原分层和交换分层均满足联合子式积定理。所得各层行列式的积非零，在两侧调和且为给定行权重与阶梯列权重的联合最高向量。 [数学证明 · 两侧分层给出非零联合最高权子式积](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicExists.lean#l60-islayeringjoint_highest_prod_det) · [Lean 源码 · 验证两套层的相容、闭合与权重计数](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=215#L209)

[Lean 源码](/?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean&view=source&end=216#L191)
