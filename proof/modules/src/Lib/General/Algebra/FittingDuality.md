# 相对长度、关系模与 Fitting 理想

### L25 DVR

离散赋值环结构由整环性质和 IsDiscreteValuationRing 性质组成。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source#L25)

### L28 QuotSpan

令 QuotSpan $a$ 为主理想 $(a)$ 的商环 $O/(a)$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source#L28)

### L32 PadicIntegerRing

该结构记录 $O$ 上的 $\mathbb Z_\ell$ 代数结构，要求 $O$ 为特征零的离散赋值环，在 $\mathbb Z_\ell$ 上有限自由，并且其非零理想的商有限。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=33#L32)

### L35 类型类实例 L35

由 $a\ne0$，主理想 $(a)$ 非零。对它应用 Ring.HasFiniteQuotients 的有限性字段。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source#L35)

### L39 relEval

对有限支撑矩阵函数 $f$，关系求值为 $c\mapsto\sum_g f(g)c(g)$。由矩阵作用的双线性和有限求和的线性性，这是 $O$ 线性映射。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source#L39)

### L43 obeying

满足 $R$ 中全部关系的函数模定义为各 $f\in R$ 的关系求值映射的核的交。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source#L43)

### L47 mapRel

对 $f$ 的各矩阵条目应用 $e$。零矩阵仍为零，所得函数的支撑包含于 $f$ 的有限支撑中，因此仍是有限支撑函数。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source#L47)

### L51 relationsOn

定义 $Z$ 的关系集为对每个 $z\in Z$ 求值均给出零向量的有限支撑矩阵函数。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source#L51)

### L54 relLength

在 $S$ 内取 $T$ 拉回的子模 $S\cap T$，定义相对长度为商 $S/(S\cap T)$ 的 $A$ 模长度。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source#L54)

### L56 relLength_ker

限制 $f$ 的定义域到 $S$。其核为 $S\cap\ker f$，像为 $f(S)$，由 quotKerEquivRange 的线性同构，两者对应的商和像长度相等。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=57#L56)

### L59 relLength_eq_length_map_mkQ

对商映射 $M\to M/T$ 应用 L56。其核恰是 $T$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=60#L59)

### L62 relLength_comap

将 $f$ 与 $M'\to M'/T'$ 复合，其核为 $f^{-1}(T')$，$S$ 的像是 $f(S)$ 在商中的像。分别用 L56 和 L59 即得。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=63#L62)

### L65 relLength_iInf_le

由各个商映射构造 $S/(S\cap\bigcap_i T_i)\to\prod_i M/T_i$，并把每个因子的目标限制到 $S$ 的像。若各分量为零，则代表元在所有 $T_i$ 中，因此该映射单射。对长度用单射单调性及有限积的长度可加性，再以 L59 将各像的长度写成相对长度。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=67#L65)

### L69 relLength_add_length_inf

包含和商映射组成短正合列 $0\to S\cap T\to S\to S/(S\cap T)\to0$。用 length_eq_add_of_exact 和加法交换律。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=71#L69)

### L73 relLength_bot

恒等映射的核为零，$S$ 在它下的像为自身。在 L56 取恒等。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=74#L73)

### L78 smul_quot_eq_zero_of_dvd

若 $a\mid p$，则 $p$ 的像在 $O/(a)$ 为零，故以 $p$ 作用在任一商元素上都为零。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=79#L78)

### L81 nsmul_quot_eq_zero

自然数倍加法等于相应标量的乘法。把 $\ell^M$ 的整除式代入 L78。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=82#L81)

### L84 mem_obeying

展开 obeying 为核的交。属于这个交等价于对每个 $f\in R$ 属于它的核，亦即每个求值为零。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source#L84)

### L86 comp_mem_obeying_iff

将 $\phi$ 移过矩阵作用的有限和。对每个关系及每个输出坐标，先把 $c$ 送入 $B'$ 再求值，与在 $B$ 中求值后施加 $\phi$ 相同。用 L84 逐分量判定为零。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=87#L86)

### L89 comp_mem_obeying

若 $z\in Z$，relationsOn 的定义给出每个关系在 $z$ 上求值为零。由 L86，将各坐标送入 $O/(a)$ 后仍满足所有关系。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=90#L89)

### L94 cocycleRels

对每对 $g,h$ 取有限支撑关系 $\delta_{gh}I-\delta_g I-\delta_h\rho(g)$。它的求值是 $c(gh)-c(g)-\rho(g)c(h)$，所定义的集合收集所有这些关系。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=95#L94)

### L97 mem_obeying_cocycleRels

用 L84 和 L94。对每对 $g,h$，相关求值为零恰等价于所写的余循环恒等式。反过来每个生成的关系都来自这样的一对。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=98#L97)

### L100 relLength_le_of_inj

记 $U=S\cap f^{-1}(T')$。第二个假设给 $U\subseteq S\cap T$，因此 $S/U$ 满射到 $S/(S\cap T)$。第一个假设给出从 $S/U$ 到 $S'/(S'\cap T')$ 的映射，且定义 $U$ 正好取其核，故该映射单射。两次用长度单调性。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=102#L100)

### L104 relLength_mono

在 L100 用恒等映射。$S\subseteq S'$ 提供第一个条件，$T'\subseteq T$ 提供第二个条件。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=105#L104)

### L107 relLength_eq_zero

商模长度为零当且仅当商模为零。对 $S/(S\cap T)$，这恰好是 $S=S\cap T$，也即 $S\subseteq T$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source#L107)

### L109 length_mono

在 L104 取两个被商子模都为零，再用 L73。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source#L109)

### L111 length_le_of_le_map

由 L109，$\operatorname{length}T'\le\operatorname{length}f(S)$。L56 将右边写作 $\operatorname{relLength}(S,\ker f)$。L69 表明后者不超过 $\operatorname{length}S$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=112#L111)

### L118 length_obeying_relationsOn_le

设 $Z$ 有限生成，固定坐标 $i$。令 $\mathcal F$ 为有限支撑矩阵函数模，定义 $\phi:\mathcal F\to\operatorname{Hom}_O(Z,O)$，把 $f$ 送到 $z\mapsto(\operatorname{relEval}(f,z))_i$。每个满足关系的 $c$ 定义 $B$ 值线性泛函 $f\mapsto(\operatorname{relEval}(f,c))_i$。若 $f\in\ker\phi$，则将 $f$ 的各矩阵左乘矩阵单位 $E_{ii}$ 后得到 $Z$ 的一个关系，因为在 $Z$ 上的求值只有第 $i$ 坐标可能非零，而该坐标也为零。对 $c$ 用该关系，得到泛函消去 $\ker\phi$，所以泛函通过 $\mathcal F/\ker\phi$。在有限支撑函数 $\delta_g E_{ij}$ 上求值恰恢复 $c(g)_j$。故满足关系的模包含于从 $\operatorname{Hom}_O(\mathcal F/\ker\phi,B)$ 如此求值所得的像中。

$\mathcal F/\ker\phi$ 同构于 $\operatorname{im}\phi$。后者为有限自由模，其秩不超过 $\operatorname{Hom}_O(Z,O)$ 的秩，即 $\operatorname{rank}_O Z$。这里用到离散赋值环上有限无挠模自由，且 $Z$ 作为自由值函数模的子模无挠。选基以后，$\operatorname{Hom}_O(\mathcal F/\ker\phi,B)$ 是相应个数的 $B$ 的积。其长度为 $\operatorname{rank}_O(\operatorname{im}\phi)\operatorname{length}_O B$。用 L111 比较上面的像并取秩上界。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=125#L118)

### L127 length_quot_span_eq_addVal

对 $O/(a)$ 的长度使用 Ring.ord_eq_addVal，给出归一化加性赋值 $\operatorname{addVal}_O(a)$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=128#L127)

### L130 addVal_prod

$\operatorname{addVal}_O$ 将乘法送到加法。对有限乘积应用 map_prod。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=131#L130)

### L136 length_ker_le_addVal_det

用 Smith 标准形，以可逆矩阵将 $M$ 对角化，记其对角元为 $a_i$。这些变换在 $O/(p)$ 上仍可逆，故原核同构于各坐标上 $a_i$ 的零化子之积。$O/(p)$ 上的每个零化子是主子模，这是其理想在 $O$ 中的原像为主理想的结果。选一个生成元，因被 $a_i$ 杀掉，得到 $O/(a_i)$ 到该零化子的满射。用 L127，坐标长度不超过 $\operatorname{addVal}_O(a_i)$。将坐标相加并用 L130。行列式只因可逆变换而乘单位，故得所需上界。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=145#L136)

### L150 length_le_of_detecting_points

将 $z$ 送到各 $q_i$ 处的值，再用 $e$ 视作 $(O/(p))^m$ 中的向量。由探测点条件，该映射在 $Z$ 上单射。每个坐标被 $n_i$ 杀掉，所以像在 $\operatorname{diag}(n_i)$ 的核中。用 L136 及对角行列式的乘积公式。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=155#L150)

### L160 exists_matrix_addVal_det_le_length

因 $a\ne0$，乘 $a$ 把 $O^n$ 单射到 $L$，且 $L\subseteq O^n$，故 $L$ 是秩 $n$ 的自由模。取一组基作矩阵 $M$ 的行。把各 $ae_i$ 写成这组基的组合，得到系数矩阵 $N$，满足 $NM=aI$。由行列式可知两矩阵的行列式均非零。到分式域利用 $M$ 的逆得到 $MN=aI$，这个等式也在 $O$ 中成立。令 $S$ 为 $N$ 在 $(O/(a))^n$ 上按列向量作用的像。行向量 $v$ 与 $S$ 配对恒零，等价于 $vN$ 的各坐标被 $a$ 整除。若 $v=uM$，则 $vN=au$。反之若 $vN=au$，则 $(v-uM)N=0$，由 $\det N\ne0$ 得 $v=uM$。因此 $S$ 的零化子正好是 $L$。

在 $(O/(a))^n$ 上，长度等于 $N$ 的核长度加上像 $S$ 的长度。总长度是 $n\operatorname{addVal}_O(a)$，而 L136 给出核长度不超过 $\operatorname{addVal}_O(\det N)$。由 $MN=aI$，总长度又等于 $\operatorname{addVal}_O(\det M)+\operatorname{addVal}_O(\det N)$。消去有限的 $\operatorname{addVal}_O(\det N)$，得到所述不等式。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=176#L160)

### L187 Lift.relLength_trans

在 $V/L''$ 中记 $L,L'$ 的像分别为 $U,T$。由 L59 和 L69，$\operatorname{relLength}(L,L'')=\operatorname{length}U\le\operatorname{relLength}(U,T)+\operatorname{length}T$。由 L62，第一项是 $\operatorname{relLength}(L,L'+L'')$，用 L104 不超过 $m$。第二项由 L59 不超过 $n$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=189#L187)

### L194 Lift.relLength_le_of_relations

对 $t$ 归纳。$t=0$ 时，题设直接给 $L\subseteq L'$，故相对长度为零。对于 $t+1$，设 $T=\{x\in L:px\in L'\}$。则 $p^tL\subseteq T$。若 $x_j\in L$ 且 $px_j\in T$，对向量 $px_j$ 应用题设，得到系数中有 $1$ 的组合 $\sum_j a_jpx_j\in L'$，故 $\sum_j a_jx_j\in T$。归纳给 $\operatorname{relLength}(L,T)\le tm$。

商 $T/(T\cap L')$ 被 $p$ 杀掉，故是 $\mathbb F_p$ 向量空间。任取其中 $m+1$ 个向量并提升到 $T$，题设给出一个系数为 $1$ 的线性关系模 $L'$，约化后仍是非平凡关系。故此向量空间维数至多 $m$，其 $\mathbb Z_p$ 长度也至多 $m$。用 L187 合并。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=207#L194)

### L215 fittingIdeal

将所有行向量均在 $N$ 的方阵的行列式作为生成元，取其生成的理想。这是商 $R^\iota/N$ 的第零 Fitting 理想。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source#L215)

### L219 fittingIdeal.sup_smul_top_le

给定定义左端的矩阵，将每行写成 $N$ 中的向量加上 $I R^\iota$ 中的向量。模 $I$ 后，行列式等于只保留各行的 $N$ 部分所得的行列式。因此它在商环的像来自 $\operatorname{Fitt}(N)$，从而原行列式在 $\operatorname{Fitt}(N)+I$。对所有生成元应用此论证。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=223#L219)

### L226 fittingIdeal.mul_mem_of_smul_mem

写每行为 $n_i+a_iv$，其中 $n_i\in N$。按行多线性展开行列式。若一项选了至少两个 $a_iv$ 行，先提出各标量，再由重复行知其为零。若恰选一个这样的行，将外部的 $r$ 乘进该行，因 $rv\in N$ 而得到所有行都在 $N$ 的方阵。若一行也未选，该项只含 $n_i$ 行，故它的行列式在 $\operatorname{Fitt}(N)$ 中，乘 $r$ 后仍在其中。对各项求和，并将结论延伸到生成的理想。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=233#L226)

### L237 fittingIdeal.triangle

按有限指标集最大元归纳。空集取 $K=N$。非空时去掉最大元 $j$，归纳给出包含前面各 $v_i$ 的 $K_0\supseteq N$，其 Fitting 理想乘前面各 $r_i$ 的积落入 $\operatorname{Fitt}(N)$。题设使 $r_jv_j\in K_0$。令 $K=K_0+Rv_j$，L226 使 $\operatorname{Fitt}(K)$ 乘 $r_j$ 落入 $\operatorname{Fitt}(K_0)$。再乘原积并重排，得到结论。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=242#L237)

### L248 formsMod

在 $O^n$ 上取所有 $O$ 线性映射 $\Psi$ 到 $O/(p)$，要求其在 $\Phi^{-1}(N)$ 上为零。将这些映射逐个在 $z_g$ 上求值，所得函数构成像子模 formsMod，单位类型的分量视作单个坐标。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=249#L248)

### L256 mem_of_forall_form_eq_zero

令 $L=\Phi^{-1}(N)$，由题设含 $pO^n$。L160 给出 $S\subseteq(O/(p))^n$，其全体配对的零化子是 $L$。每个 $w\in S$ 给出 $\Psi_w(v)=\sum_j v_jw_j$，在 $L$ 上为零。题设使 $\Psi_w(v)=0$ 对所有 $w$ 成立。由零化子刻画，$v\in L$，即 $\Phi(v)\in N$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=260#L256)

### L265 fittingIdeal.exists_cost_le_relLength

记 $\mathcal B_N=\mathrm{formsMod}(\Phi,z,N,p)$，在函数模模掉 $V$ 后记其像为 $\bar{\mathcal B}_N$，长度等于所用相对长度。对 $N$ 作诺特归纳。若题设关于所有 $\Psi$ 的消去条件已能保证 $\Phi(v)\in N$，直接取 $K=N,c=1$。否则选一个满足该消去条件但 $\Phi(v)\notin N$ 的 $v$。因 $p\Phi(v)\in N$，沿 $p$ 的不可约因子分解取临界一步，得到 $a\in O$ 和均匀化元 $\varpi$，使 $\Phi(av)\notin N$ 而 $\Phi(\varpi av)\in N$。令 $N_1=N+R\Phi(av)$，则 $N_1$ 严格包含 $N$。

$\bar{\mathcal B}_{N_1}\subseteq\bar{\mathcal B}_N$，并且严格。否则每个消掉 $\Phi^{-1}(N)$ 的 $\Psi$ 都可选一个消掉 $\Phi^{-1}(N_1)$ 的 $\Psi'$，使 $(\Psi-\Psi')\circ z\in V$。利用 $v$ 的消去性质，$(\Psi-\Psi')(av)=0$。由于 $\Phi(av)\in N_1$，$\Psi'(av)=0$，遂得所有这类 $\Psi$ 都杀掉 $av$。L256 会推出 $\Phi(av)\in N$，矛盾。由 Order.height_add_one_le，该严格包含给 $\operatorname{length}\bar{\mathcal B}_{N_1}+1\le\operatorname{length}\bar{\mathcal B}_N$。

对 $N_1$ 应用归纳假设，得到 $K\supseteq N_1$ 和 $c_1$，并保留所求的消去条件。由 $\varpi\Phi(av)\in N$ 及 L226，$\varpi$ 将 $\operatorname{Fitt}(N_1)$ 乘入 $\operatorname{Fitt}(N)$。故取 $c=c_1\varpi$，其作用满足要求。其赋值是 $\operatorname{addVal}_O(c_1)+1$，由归纳上界和严格包含的长度不等式不超过 $\operatorname{length}\bar{\mathcal B}_N$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean&view=source&end=280#L265)
