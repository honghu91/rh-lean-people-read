# CM 扩张步、基变换下降与附随表示的行列式

### L29 QZChar.stepField

令 $\xi(g)=\chi(g)+\chi(g^c)$。取 $\Omega$ 中被 $\ker\xi$ 逐点固定的域，作为 stepField。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FAttachedDeterminant.lean&view=source#L29)

### L31 类型类实例 L31

$\ker\xi$ 在复共轭下稳定，因为共轭只交换 $\xi$ 的两项。故 $\Omega$ 的复共轭限制到 stepField。对任一复嵌入，先延拓到 $\Omega$，比较延拓与两边的复共轭。exists_smul_emb_eq 给实现差异的 $g$；由它的等式及共轭的对合性，$g^c=g^{-1}$，所以 $g\in\ker\xi$。它在固定域上恒等，表明所限共轭在每个嵌入下确实实现复数共轭。用 isCMField_of_forall_exists_conj 得 CM 性。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FAttachedDeterminant.lean&view=source&end=35#L31)

### L39 类型类实例 L39

对每个上方无穷位置，用其代表嵌入或共轭嵌入，使之限制为下方所给 CM 型的代表。两者构成同一个位置；由 Φ_eq_or、共轭与限制交换及共轭的对合性，所得 CM 型恰由这一限制条件刻画。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FAttachedDeterminant.lean&view=source&end=44#L39)

### L48 类型类实例 L48

将 $E$ 的 StablyUnram 见证沿 $E\hookrightarrow\operatorname{stepField}(\chi)$ 嵌入。map_of_injective 保持见证所需的关系。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FAttachedDeterminant.lean&view=source&end=49#L48)

### L54 QZChar.not_dvd_differentIdeal_stepField

取 $u$ 上方的 $\Omega$ 位置 $A$。由假设惯性群包含在固定域的定义子群中，分歧在塔中的公式使 $u$ 的分歧指数为 $1$。用 ramificationIdx_eq_one_iff 及 not_dvd_differentIdeal_iff 得所求。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FAttachedDeterminant.lean&view=source&end=58#L54)

### L63 isStep_stepField

$\xi$ 被 $p$ 杀死且在 $g_0$ 上非零，所以其像是 $\mathbb Q/\mathbb Z$ 中唯一的 $p$ 阶子群。由固定域次数公式，扩张次数是核的指数，即 $p$。ideleChar 的核开，因为连续 Artin 特征的核开，取指数只扩大核。Artin 映射杀主 idèle；对 $z\bar z$，abelianLift_symmetrise 把取值为 $1$ 化为由 $\xi$ 切出的 Artin 范数判据。最后，若整数迹像为真理想，取包含它的有限素位 $u$。迹对 $p$ 次扩张中的 $1$ 为 $p$，故 $u\mid p$。若所有整数迹落在 $u$，则 $u^{-1}\mathcal O_{E'}$ 中元素与整数的配对迹均为整数，故这个分式理想包含于余不同理想。取逆推出不同理想含于 $u\mathcal O_{E'}$，从而被任意上方素位整除。该素位由 L54 不分歧，矛盾。故迹理想含 $1$，其原像给 IsStep 所需见证。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FAttachedDeterminant.lean&view=source&end=83#L63)

### L90 exists_step_of_local_char

令 $S$ 包括 $w,\bar w$ 及所有 $p$ 上方位置。把 $\chi$ 放在共轭位的 idèle 分量上，用 grunwald 延拓为阶除 $p$ 的全局特征 $\nu$，保留 $S$ 上的全部取值及剩余域阶非素数的位置的单位值。于是 $\nu$ 在 $w$ 平凡、$\nu+\nu^c$ 在 $w$ 恢复 $\chi$。对于 $p$ 上方的单位，用 $\gcd(p,q-1)=1$、阶除 $p$ 及给定的温和性得原局部特征在这些单位上平凡。对共轭固定的位置，用 isSplit_of_q_prime 及 Grunwald 的单位匹配。由 Artin 局部单位与惯性对应，$\nu+\nu^c$ 在这两类位置均无分歧。$x_0$ 的非平凡值给 $w$ 的分解群中的非零像；该像为全 $p$ 阶群。L63 给 $p$ 次扩张和 IsStep，分解群指数公式给 $w$ 上方唯一素位；因 $w$ 与 $\bar w$ 不同，上方该位也分裂。选取被 $A$ 支配的上方素位。再用共轭固定位置的无分歧性及 nonempty_weilData_of_unramified 给扩张的 Weil 数据。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FAttachedDeterminant.lean&view=source&end=115#L90)

### L124 exists_quadratic_step

令 $k=|\mathcal O_E/(4)|$、$R=4n(2n)^k$，写 $R=2^j b$，$b$ 奇。令 $C=1+b(2+8b)$，用指定余类中任意大的素数取 $q$，使 $Cq\equiv-1\pmod R$，并令 $q$ 大于 $C$、$n$ 与绝对不同理想范数的乘积。置 $D=Cq$。于是 $D\equiv3\pmod4$ 而 $q\equiv1\pmod4$，可将 $q$ 写成两个整数平方之和。StablyUnram 给 $i^2=-1$ 及相应整数生成元 $\omega$；由源码的 $\alpha=(1+2b\omega)(s+ti)$ 和平方和，得 $\alpha\bar\alpha=D$。在 $n$ 上方的素理想的 $k$ 次幂用中国剩余定理选 $s_0$，在每对共轭位置按先后指定 $\alpha$ 与 $1$ 的余类。令 $t_0=s_0\bar s_0$，若 $s_0=0$ 则用 $1$。此选择保证在每个 $w\mid n$，或者有显式 $u$ 使 $1-\alpha t_0u^2\in w^k$，或者 $w=\bar w$、$w$ 奇且 $\alpha t_0$ 是局部单位。

取 $b_0^2=\alpha t_0$ 于 $\Omega$，令二次特征 $\chi$ 记录 Galois 元素在 $b_0$ 上的符号。由两种符号相乘可知它是连续群特征。置 $y=(i/t_0)b_0\overline{b_0}$，则 $y^2=-D$，而 $\chi+\chi^c$ 的核正是固定 $y$ 的群。局部估计如下。若 $1-xu^2\in w^k$ 且 $c^2=x$，翻转 $c$ 符号的分解群元素会令 $1+cu$ 和 $1-cu$ 有同一赋值；由两者的和及积的赋值推出 $4\in w^k$。这与 $k=|\mathcal O_E/(4)|$ 矛盾，因 $|\mathcal O_E/w|^k>k$。因为 $D+1$ 被 $R$ 整除，这一估计用于 $y$，使 $2n$ 上方分解群固定 $y$。用于 $b_0$ 则给所述第一种局部情形；在第二种情形，惯性固定奇特征局部单位的平方根。由此在 $n$ 上方有分解群落入 $\ker(\chi+\chi^c)$、惯性落入 $N$，并且分裂位置的整个分解群落入 $N$。

在 $q$ 上任取素位 $P$，$q$ 的选择确保 $D$ 在其上赋值为一，故可取惯性元翻转 $y$。所以 $\chi+\chi^c\ne0$，且它在 $2$ 上方无分歧，L63 给二次 IsStep。$y$ 将 $\mathbb Q(\sqrt{-D})$ 嵌入固定域；由于 $D\equiv-1\pmod n$，该二次域整数生成元 $c_0$ 在 $n$ 上方满足 $c_0(1-c_0)=0$。相应素位含 $c_0$ 或 $c_0-1$，其中所含者与共轭互素，因为和为 $1$ 或 $-1$，得到 IsSplitPrimeToDisc。最后取范数界 $P.q$。$P$ 的惯性元与共轭位置上的共轭惯性元在 $(\chi,\chi^c)$ 的二元符号商中生成全群，因为前者两坐标不同，后者交换两坐标。任何满足假设的 $H$ 均包含它们，所以可用 $H$ 中元素把任意 $g$ 调整到 $N$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FAttachedDeterminant.lean&view=source&end=194#L124)

### L202 IsWeakBaseChange.exists_attached_descent

令 $L=\operatorname{stepField}(\chi)$，$N$ 为两开的核的交。开嵌入的限制比较使 $r'|_N$ 连续且保留相应半单条件。在 mostFrobenii 过滤子除去有限分歧位、弱基变换的例外位和两个特征系统的例外位。对于落入 $N$ 的剩余 Frobenius，分解群也落入 $N$，故该处在 $L/E$ 完全分裂，并且局部扭曲特征平凡。弱基变换给两边 Hecke 算子的特征值一致；用特征向量非零，识别整个 Hecke 多项式。mostFrobenii_push 将 $r'$ 的附随估计送到 $N$，得到 $r'|_N$ 附随于 $P$。任一附随于 $P$ 的 $r$ 在 $N$ 上与它迹相同，半单表示由迹得到交织共轭。以这对互逆交织矩阵和开的子群 $N$ 应用 local_clauses_of_retract，得到有限型、跳跃及消灭多项式的下降；跳跃重标号用 CMOver.mem_type_iff。$N$ 上矩阵共轭直接给行列式相等。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FAttachedDeterminant.lean&view=source&end=232#L202)

### L241 Attached.exists_det_eq_avatar

对有限 idèle $x$，用标量平移 $z(x)=(x/\bar x)I$。由非零特征向量 $f$，所有在 $f$ 上按数乘作用的 $z(x)$ 所给标量唯一，构成其定义子群上的乘法特征。用 exists_monoidHom_extend 将它延拓到所有有限 idèle。形式的开右稳定子使所得特征的核开。对于主 idèle，将该中心平移改写成有理点的左作用，按 $f$ 的变换律及 schur_smul 算出无穷型；选代数化权 $-2\binom{|n|}{2}$。得到每个嵌入的指数为
$\pm\bigl(|n|\kappa_2+\sum_{0\le i<|n|}i\kappa_1(i)\bigr)-\binom{|n|}{2}$，符号由是否属于所选 CM 型决定。

在分裂位置，$z$ 对局部 idèle 正是 atSplit 的标量矩阵。单位的公式由该特征在有效作用子群上的定义得到。均匀化元的公式用 heckeSplit_dual 与 heckeGL_zero，将特征多项式常数项识别成标量平移的特征值和符号因子。故在 mostFrobenii 上，avatar 的值与 $\iota((-1)^{|n|}P_w(0))$ 最终相同。由附随表示的系数趋近及 avatar 的 Frobenius 趋近，用极限唯一性得到任意 $g$ 上的行列式公式。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FAttachedDeterminant.lean&view=source&end=276#L241)
