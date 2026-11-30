# Colmez 周期环与理想进完备化

### L25 类型类实例 L25

由 ofTensorProduct_surjective_of_finite，有限模的进完备化由 $\widehat S\otimes_S M$ 满到。因 $S$ 预完备，$\widehat S$ 的每个元素都来自 $S$，故 $\widehat S\otimes_S M$ 由原模的自然像满到。复合后正是 $M$ 到其完备化的自然映射，所以 $M$ 预完备。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source&end=27#L25)

### L29 isHausdorff_of_injective_pi

若 $x,y$ 在 $M$ 的进完备化中有相同自然像，将等式经 $\operatorname{pr}_i\circ f$ 的完备化映射送到 $\widehat F$。自然性给出 $f(x)_i,f(y)_i$ 在其中像相同。$F$ 分离，故各分量相等，再用 $f$ 单射得 $x=y$。自然映射单射等价于进分离。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source&end=32#L29)

### L34 isAdicComplete_of_free

自由模选择一组基，所得坐标映射到 $S$ 的函数积为单射。用 L29 得分离性，再用 L25 从有限性与基环完备性得到预完备性。两个条件合起来给出进完备。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source&end=35#L34)

### L39 exists_adic_extension

设帽号表示 $I$ 进完备化。模 $I$ 的满射性由 map_surjective_of_mkQ_comp_surjective 推到 $\widehat\beta:\widehat F\to\widehat M$。若 $u\in\ker\widehat\beta$，对任意 $n$ 取它模 $I^{2n}$ 的代表 $f_n$。于是 $\beta(f_n)\in I^{2n}M$，由控制条件有 $g(f_n)\in I^nC$。该代表也给出 $\widehat g(u)$ 在第 $n$ 层的分量，故所有分量都为零。
 
因此 $\widehat g$ 可经 $\widehat F/\ker\widehat\beta\simeq\widehat M$ 下降。将 $M$ 送入 $\widehat M$，再以完备性识别 $\widehat C$ 与 $C$，得到 $G$。完备化自然映射与 $\beta,g$ 交换，故 $G(\beta f)=g f$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source&end=44#L39)

### L48 comap_span_pow_smul_le

对 $n$ 归纳。$n=0$ 时理想含 $1$。若 $\beta x=t^{n+1}v+au$，先由模 $(t,a)$ 的反射条件写 $x=tc+au'$。于是 $t(\beta c-t^n v)=a(u-\beta u')$。若 $t=0$，原式已给 $x=au'$。否则用题设得 $\beta c=t^n v+aw$。归纳假设使 $c\in(t^n,a)F$，代回 $x=tc+au'$，得 $x\in(t^{n+1},a)F$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source&end=53#L48)

### L56 Lift.AdicBasis

一个 $I$ 进拓扑基由索引集、基向量 $b_i$ 和线性坐标 $\lambda_i:M\to S$ 组成。有限支撑线性组合的像模 $IM$ 必须满射，且对任意有限支撑 $f$，$\lambda_i(\sum_j f_jb_j)=f_i$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source&end=59#L56)

### L64 Lift.exists_adicBasis

把给定的模 $IM$ 线性无关集延为 $M/IM$ 的基，取其在 $M$ 中的原向量作为 $b_i$。令 $F=\bigoplus_i S$、$\beta(f)=\sum_i f_ib_i$。约化的基给出模 $I$ 的满射性；约化线性无关性还使 $\beta^{-1}(IM)\subseteq IF$。
 
将 L48 先用在 $t=z,a=p$。因 $z$ 在 $M/pM$ 上可消去，这给出 $(z^n,p)$ 的反射。再用 L48 取 $t=p,a=z^n$。若 $p=0$，它的析取条件直接成立。若 $p\ne0$ 且 $z^n w=py$，先在 $M/pM$ 上逐次消去 $z$ 得 $w=pc$，再用 $p$ 的单射性得 $y=z^n c$。第二次应用遂给出 $(p^n,z^n)$ 的反射。另外 $I^{2n}\subseteq(p^n,z^n)\subseteq I^n$，因为前一个理想幂的每个生成单项式至少含 $p^n$ 或 $z^n$。
 
所以 $\beta f\in I^{2n}M$ 时，每个系数 $f_i$ 在 $I^n$ 中。按 L39，将 $F$ 的第 $i$ 个系数投影延到 $M$，得到 $\lambda_i$。延拓等式正是坐标对偶条件，而原向量集包含在所选向量中。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source&end=78#L64)

### L81 nsmulRange

$nX$ 是加法群自同态 $x\mapsto nx$ 的像，带其自然的加法子群结构。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source#L81)

### L85 nsmulRange.map_mem

若 $x=ny$，线性映射保持加法和自然数倍，所以 $f(x)=nf(y)$，给出所需成员关系。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source&end=86#L85)

### L88 nsmulRange.mem_span_pow_smul_top_iff

$(p)^k$ 是由 $p^k$ 生成的主理想，其对全模的作用子模恰由所有 $p^k y$ 给出。环中的自然数标量作用等于加法自然数倍，因此就是 L81 的子群。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source&end=90#L88)

### L97 free_finite_of_rank_le

用 L64 得拓扑基。若某个有限线性组合为零，逐个施行坐标得到全部系数为零，故基向量线性无关。其基数不超过模的秩，故由题设有限。相应的有限秩自由模 $F$ 由 L34 进完备，线性组合映射模 $I$ 满射，于是在进完备化上满射。给 $y\in M$，把它的完备化像从 $F$ 提升，再用 $M$ 的分离性得原等式，故线性组合映射满射。连同坐标所给的单射性，它把 $M$ 识别为有限秩自由模。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source&end=104#L97)

### L114 Lift.AdicBasis.coord_sub_mem_pow

对题设差应用线性坐标 $\lambda_i$，它把 $I^n A$ 送入 $I^nS=I^n$。再用坐标的对偶条件，把线性组合的 $i$ 坐标换成 $f_i$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source&end=115#L114)

### L119 Lift.AdicBasis.eventually_sub_sum_mem

模 $I$ 满射推出完备化上的线性组合映射满射。因此对 $y$ 和第 $n$ 层，可取有限支撑 $f$ 使 $y-\sum_i f_i b_i\in I^nA$。由 L114，每个真实坐标与 $f_i$ 相差 $I^n$ 中的元素。任何包含 $\operatorname{supp}f$ 的有限集 $F$ 都包含原组合的全部项，并且用真实坐标替换各项只改变 $I^nA$ 中的量。这样的 $F$ 最终总会出现。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source&end=124#L119)

### L127 Lift.AdicBasis.mem_of_coord

用 L119 选一个有限和，使它与 $y$ 的差在 $I^nA\subseteq P$。由逐项条件，该有限和也在 $P$，所以 $y\in P$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source&end=129#L127)

### L131 Lift.AdicBasis.eq_zero_of_coord

若所有坐标为零，所有坐标项属于任意 $I^nA$。由 L127 得 $y\in I^n A$ 对每个 $n$ 成立。分离性使这些子模的交为零。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source&end=132#L131)

### L142 Amax

先取 $A_{\inf}[T]/(pT-\xi)$，再对其中的主理想 $(p)$ 作进完备化，得到 $A_{\max}$。商和完备化的标准代数映射给出所列环结构与标量塔。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source&end=143#L142)

### L146 BPlus

把 $A_{\max}$ 的 $p$ 反演得到 $B^+$。原有的 $A_{\inf}$ 和 $\mathbb Z_p$ 结构经自然映射复合，形成所列标量塔。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source&end=147#L146)

### L151 Bcris

Bcris 定义为 $B^+$ 在 $\mu$ 的像处的局部化。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source#L151)

### L155 BdRPlus

$B_{\mathrm{dR}}^+$ 定义为 $B^+$ 对 $\xi$ 的像生成的理想作进完备化。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source#L155)

### L158 派生实例 L158

写 $B=B^+$。$B_{\mathrm{cris}}$ 是 $B$ 在 $\mu$ 的像处的局部化，$B_{\mathrm{dR}}^+$ 是 $B$ 对 $\xi$ 的像所生成理想的完备化。局部化与逐级商环的逆极限都是交换环，并各有标准的从 $B$ 出发的环映射。把 $R$ 和 $S$ 到 $B$ 的映射分别与这些标准映射复合。$B$ 上原有的标量塔等式在复合后仍成立，因而得到两种周期环上的 $R$-代数结构和相应的标量塔。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source#L158)

### L162 类型类实例 L162

$A_{\max}$ 作为环对自身的 $(p)$ 已完备。当限制到任意给定基环 $R$ 时，$R$ 的 $p$ 在该环中仍是同一自然数标量。由 isAdicComplete_over_base 可沿标量限制转移完备性。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source&end=163#L162)

### L166 amaxImage

amaxImage 是标准映射 $A_{\max}\to B^+$ 的像，其中该映射视为 $A_{\inf}$ 代数同态。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source#L166)

### L169 Amax.X

取商环中的根，即多项式变量 $T$ 的类，再送入进完备化。这给出 $X\in A_{\max}$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source#L169)

### L173 isLocalizationAway_p_bPlus

$B^+$ 按定义是 $A_{\max}$ 在 $p$ 的幂组成的乘法集处的局部化，故有 Away 实例。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source#L173)

### L175 类型类实例 L175

Bcris 按定义把 $\mu$ 的幂反演，故具有关于 $\mu$ 的 Away 实例。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source#L175)

### L177 BPlus.isUnit_p

局部化将被反演的元素 $p$ 送成单位，应用 algebraMap_isUnit。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source#L177)

### L181 OC.toPadicIntAlgHom

先在整数环 $\mathcal O_C$ 中比较 $f\circ\operatorname{algebraMap}_{\mathbb Z_p,R}$ 和标准嵌入 $\mathbb Z_p\to\mathcal O_C$。两条环同态在自然数上相等。给定 $z\in\mathbb Z_p$ 和 $n$，用 appr_spec 取自然数 $a_n$，使 $p^n$ 整除 $z-a_n$。两条同态在 $z$ 处的值之差遂属于 $p^n\mathcal O_C$，由 $\mathcal O_C$ 的 $p$ 进分离性及 ringHom_ext_of_approx 得到同态相等。再复合包含 $\mathcal O_C\hookrightarrow\mathbb C_p$，即验证了所得环同态保持 $\mathbb Z_p$ 标量。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source&end=184#L181)

### L186 p_mul_X

在加入根的商环中 $pT-\xi=0$。将这一等式送入完备化，得到 $pX=\xi$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source#L186)

### L189 Amax.p_mem_nonZeroDivisors

先在完备化前验证无 $p$ 扭。若 $p f$ 是 $pT-\xi$ 的倍数，使用 $p$ 在 $A_{\inf}[T]$ 中的素性。因 $\xi$ 的 Witt 常系数模 $p$ 非零，$p$ 不整除 $pT-\xi$，故整除另一因子。消去 $p$ 后，$f$ 本身也是 $pT-\xi$ 的倍数，故商中乘 $p$ 单射。用 isSMulRegular_completion 将此正则性传到进完备化。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source&end=193#L189)

### L195 Amax.exists_lift

将系数按 $f$ 映射、根送到 $x$，由于 $f(\xi)=px$，AdjoinRoot.lift 给出商环同态。它保持 $p$ 进理想，因此诱导完备化同态，再由 $R$ 完备性回到 $R$。自然性保证在 $A_{\inf}$ 上等于 $f$、在 $X$ 上取值 $x$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source&end=198#L195)

### L200 Amax.p_pow_dvd_of_mem_pow

由 L186，$p,\xi$ 在 $A_{\max}$ 中都落入 $(p)$。因此 $(p,\xi)^n$ 的像落入 $(p)^n=(p^n)$，这就是所需整除。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source&end=202#L200)

### L204 Amax.exists_p_pow_dvd_sub_aeval

用进完备化的 exists_approx，模 $p^n$ 取一个来自未完备商环的代表。再沿多项式到该商环的满射取其多项式代表 $P$，即得 $a-P(X)$ 被 $p^n$ 整除。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source&end=206#L204)

### L208 Amax.exists_algebraMap_eq_p_pow_mul_sub

由 L204 写 $y-p^nw=P(X)$。令 $d$ 为 $P$ 的自然次数。逐项乘 $p^d$ 并用 $pX=\xi$，得到 $p^d P(X)=\sum_i P_i p^{d-i}\xi^i$，这是 $A_{\inf}$ 的元素的像。取这一元素为 $a$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source&end=210#L208)

### L215 actAmax

Frobenius 与 Galois 的复合在 $A_{\inf}$ 上把 $\xi$ 送入 $(p,\xi)$。由 L200，其像在 $A_{\max}$ 中可除以 $p$，故 L195 将每个作用延到 $A_{\max}$。为证延拓唯一，对任意 $y,n$ 用 L208 写 $p^d(y-p^nw)=a$，其中 $a$ 来自 $A_{\inf}$。两个延拓在 $a$ 上相同，均固定 $p$，由 L189 消去 $p^d$，得它们在 $y$ 上的差是 $p^n$ 的倍数。对所有 $n$ 用分离性得相等。由唯一性，延拓的恒等和复合法则跟随原作用。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source&end=219#L215)

### L221 类型类实例 L221

L215 的延拓在自然系数映射上限制为原有 $A_{\inf}$ 作用。由 smulDistribClass_of_tower，这给出标量映射与作用的相容性实例。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source&end=222#L221)

### L225 actBPlus

Frobenius 与 Galois 作用固定 $p$，故保持反演条件。用 locAction 将作用延到 $B^+$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source#L225)

### L227 类型类实例 L227

局部化作用按 lift_eq 在 $A_{\max}$ 的自然像上等于原作用，因而满足相应的标量相容性。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source#L227)

### L229 类型类实例 L229

从 $A_{\inf}$ 到 $B^+$ 的结构映射经 $A_{\max}$。先用 L221 再用局部化的 lift_eq，得到复合也与作用相容。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source#L229)

### L231 类型类实例 L231

$\mathbb Z_p$ 的每个非零元素按 PadicInt.unitCoeff_spec 是一个单位乘 $p$ 的幂。它们的像在 $B^+$ 都为单位，因此 $\mathbb Z_p$ 的结构映射经其分式域 $\mathbb Q_p$ 唯一延拓，得到所需代数结构。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source&end=232#L231)

### L234 类型类实例 L234

L231 的局部化延拓在 $\mathbb Z_p$ 上保持原结构映射，由 lift_eq 得两个标量映射的复合等于原映射，所以构成标量塔。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source#L234)

### L237 associated_p_frobEnd_xi

由 associated_p_xi_sub_teichmuller，写 $\xi=p u+[c]$，其中 $u$ 为单位、$[c]$ 为相应 Teichmüller 元。对等式作 Frobenius，得 $\varphi(\xi)=p\varphi(u)+[c]^p$。因为 $[c]\in(p,\xi)$ 且 $p\ge2$，L200 使 $[c]^p$ 在 $A_{\max}$ 中被 $p^2$ 整除。于是该像等于 $p(\varphi(u)+p z)$。$\varphi(u)$ 为单位，向单位加入 $p$ 的倍数在此 $p$ 进完备环中仍为单位（isUnit_of_dvd_sub）。这给出所需相伴关系。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source&end=242#L237)

### L246 isUnit_smul_of_dvd_mu

对 $m=(n,g)$ 证明 $\varphi^n(g(a))$ 的像在 $B^+$ 中整除 $\mu$。当 $n=0$，$a\mid\mu$、$\mu=\varphi(\tau)$，且 $g(\tau)$ 与 $\tau$ 相伴。因 Galois 作用与 Frobenius 交换，得到 $g(a)\mid\mu$。归纳步对整除式施 Frobenius，右侧成为 $\varphi(\mu)=\varphi(\xi)\mu$。由 L237，$\varphi(\xi)$ 在已反演 $p$ 的 $B^+$ 中为单位，故仍整除 $\mu$。最后 $\mu$ 在 Bcris 中被反演，整除它的元素在那里为单位。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source&end=250#L246)

### L253 actBcris

由 L246，任一作用把 $\mu$ 的像送成 Bcris 中的单位，满足 locAction 的延拓条件。因此作用延到 Bcris。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source&end=254#L253)

### L256 类型类实例 L256

$R\to B^+$ 已与作用相容。由 lift_eq，$B^+\to\mathrm{Bcris}$ 同样如此，故复合的标量映射相容。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source&end=257#L256)

### L261 thetaAmax

Fontaine 的 $\theta$ 杀掉 $\xi$，故在 L195 中取 $x=0$ 可延到 $A_{\max}$，目标取 $p$ 进完备的 $\mathcal O_C$。选择该延拓作为 thetaAmax。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source#L261)

### L264 thetaBPlus

先用 L181 将 thetaAmax 视为 $\mathbb Z_p$ 代数同态到 $\mathbb C_p$。因 $p$ 的像可逆，沿 $B^+=A_{\max}[1/p]$ 延拓。两边的 $\mathbb Q_p$ 结构都来自同一分式域延拓，故该映射也为 $\mathbb Q_p$ 代数同态。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source&end=265#L264)

### L269 thetaAmax_algebraMap

根据 L261 的选取条件，延拓在每个 $A_{\inf}$ 元素上取 $\theta$ 的值。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source#L269)

### L273 thetaBPlus_algebraMap_Amax

用局部化延拓的 lift_eq，在 $A_{\max}$ 的像上得到原 thetaAmax 值在 $\mathbb C_p$ 中的包含。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source#L273)

### L275 thetaBPlus_ainf

先在 $A_{\max}$ 像上用 L273，再对其中来自 $A_{\inf}$ 的元素用 L269。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source&end=276#L275)

### L279 thetaBPlus_surjective

每个 $z\in\mathbb C_p$ 都可写为 $p^{-n}a$，其中 $a\in\mathcal O_C$。由 theta_surjective 选 $b\in A_{\inf}$ 使 $\theta(b)=a$，则 $p^{-n}b$ 在 $B^+$ 中的像为 $z$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source&end=281#L279)

### L289 Amax.exists_reduction_mod_p

置 $D=A_{\inf}/(p,\xi)$。环 $D[T]$ 中 $p,\xi$ 都是零，因而对相应零理想完备。在 L195 中将系数约化到 $D$、将 $X$ 送到 $T$，构造所需映射。它在每个 $P(X)$ 上恰给逐系数约化，且这些多项式的像满到 $D[T]$。
 
$p$ 的倍数必被杀掉。反之，若某个 $y$ 被杀掉，用 L204 取模 $p$ 的多项式近似 $P(X)$，则 $P$ 的约化为零。因此 $P$ 的各项系数在 $(p,\xi)$ 中。借 $pX=\xi$，$P(X)$ 被 $p$ 整除，连同原近似误差得到 $p\mid y$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source&end=297#L289)

### L299 Amax.p_pow_dvd_of_monic_mul

由 L289，模 $p$ 后 $f$ 仍是首一多项式。首一多项式在任何系数环的多项式环中是非零因子，所以若 $f(X)y$ 被 $p$ 整除，则 $y$ 被 $p$ 整除。迭代此结论，每次用 L189 从原等式消去一个 $p$，得任意 $m$ 的反射，这就是 pow_dvd_of_map 的此例。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source&end=301#L299)

### L305 Amax.exists_p_pow_mul_eq_add

写 $\xi-pb=\nu g$。先证明每个 $z\in A_{\max}$ 都可写为 $c_1+(X-b)c_2$，其中 $c_1\in A_{\inf}$。由 L204 先模 $p$ 用多项式近似，再除以首一多项式 $T-b$，取其常数余项，得到所需形状的模 $p$ 近似。为去掉误差，对从 $A_{\inf}\oplus A_{\max}$ 取上述组合的加法映射使用 mem_range_of_approx。源的两个 $p$ 进差分都满射，目标的差分单射，故模 $p$ 的逐次逼近能解成精确等式。
 
对 $n$ 归纳，$n=0$ 取 $a=0,z=y$。若 $p^n y=a+\nu^n z$，按上式写 $z=c_1+(X-b)c_2$。乘 $p$，用 $p(X-b)=\nu g$，得到 $p^{n+1}y=p(a+\nu^n c_1)+\nu^{n+1}g c_2$，第一个项仍来自 $A_{\inf}$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source&end=312#L305)

### L316 Amax.mem_span_pow_of_p_pow_dvd

对 $m$ 归纳。若 $m=0$，理想幂是全环。设 $p^{m+1}\mid a$ 在 $A_{\max}$ 中成立，送到 $\mathcal O_C$，再用 $\theta$ 满射，取 $c\in A_{\inf}$ 使 $\theta(a)=p^{m+1}\theta(c)$。由 theta_eq_zero_iff_xi_dvd，写 $a=p^{m+1}c+\xi b$。因此在 $A_{\max}$ 中 $p^{m+1}\mid \xi b=pXb$。由 L189 消去 $p$，再对首一多项式 $T$ 用 L299，得 $p^m\mid b$。由归纳假设 $b\in(p,\xi)^m$，故两项都属于 $(p,\xi)^{m+1}$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FAmaxStructure.lean&view=source&end=323#L316)
