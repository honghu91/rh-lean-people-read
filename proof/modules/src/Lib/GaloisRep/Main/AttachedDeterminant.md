# CM 扩张步、基变换下降与附随表示的行列式

### L29 QZChar.stepField

令 $\xi(g)=\chi(g)+\chi(g^c)$。取 $\Omega$ 中被 $\ker\xi$ 逐点固定的域，作为 stepField。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FAttachedDeterminant.lean&view=source#L29)

### L31 类型类实例 L31

$\ker\xi$ 在复共轭下稳定，因为共轭交换 $\xi$ 的两项，故 $\Omega$ 的复共轭限制到固定域。对固定域任一复嵌入，延拓成 $J:\Omega\hookrightarrow\mathbb C$。记 $c$ 为域上的复共轭。$J\circ c$ 与 $\bar J$ 在基域上相同，故有基域上的 Galois 元 $g$ 使 $J\circ c\circ g=\bar J$。再取一次复共轭，利用 $J$ 的单射性得 $(cg)^2=1$，即 $g^c=g^{-1}$，所以 $g\in\ker\xi$。$g$ 在固定域上恒等，因此限制后的 $c$ 在每个嵌入下确实实现复数共轭。由 CM 域判据得结论。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FAttachedDeterminant.lean&view=source&end=35#L31)

### L39 类型类实例 L39

对每个上方无穷位置，用其代表嵌入或共轭嵌入，使之限制为下方所给 CM 型的代表。两者构成同一个位置；由 Φ_eq_or、共轭与限制交换及共轭的对合性，所得 CM 型恰由这一限制条件刻画。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FAttachedDeterminant.lean&view=source&end=44#L39)

### L48 类型类实例 L48

将 $E$ 的 StablyUnram 见证沿 $E\hookrightarrow\operatorname{stepField}(\chi)$ 嵌入。map_of_injective 保持见证所需的关系。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FAttachedDeterminant.lean&view=source&end=49#L48)

### L54 QZChar.not_dvd_differentIdeal_stepField

取 $u$ 上方的 $\Omega$ 位置 $A$。由假设惯性群包含在固定域的定义子群中，分歧在塔中的公式使 $u$ 的分歧指数为 $1$。用 ramificationIdx_eq_one_iff 及 not_dvd_differentIdeal_iff 得所求。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FAttachedDeterminant.lean&view=source&end=58#L54)

### L63 isStep_stepField

设 $p$ 为素数，$p\chi=0$，$\xi$ 在 $g_0$ 上非零且在 $p$ 上方的惯性群上为零。于是 $\xi$ 的像为 $\mathbb Q/\mathbb Z$ 中的 $p$ 阶子群，固定域的次数是核的指标，即 $p$。连续 Artin 特征的核开，指数映射后核仍包含这个开子群。Artin 映射杀主 idèle，对 $z\bar z$ 的角色值为 $1$ 等价于 $\xi$ 给出的范数条件。还须构造整迹为 $1$ 的元素。若整数迹像是真理想，取包含它的素位 $u$。因 $\operatorname{Tr}(1)=p$，有 $u\mid p$。所有整数迹都在 $u$ 中，故 $u^{-1}\mathcal O_{E'}$ 中的元素与任意整数的配对迹为整，进而 $u^{-1}\mathcal O_{E'}$ 包含于余不同理想。取逆得不同理想包含于 $u\mathcal O_{E'}$，所以被任意上方素位整除，和惯性假设推出的不分歧矛盾。因此整数迹像含 $1$，其原像给出最后一个扩张步条件。 [扩张步的条件](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean#l60-isstep) · [惯性平凡推出不分歧](/proof/notes?file=src%2FLib%2FGaloisRep%2FMain%2FAttachedDeterminant.lean#l54-qzcharnot_dvd_differentideal_stepfield) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FAttachedDeterminant.lean&view=source&end=83#L63)

### L90 exists_step_of_local_char

设 $w$ 分裂，$\chi$ 是当地阶除素数 $p$ 的非平凡温和角色。令 $S$ 包括 $w,\bar w$ 和所有 $p$ 上方的位。把 $\chi$ 放在共轭位的 idèle 分量上，用 Grunwald 定理延拓为阶除 $p$ 的全局角色 $\nu$，保留 $S$ 上的全部局部取值，以及剩余域阶非素数的位点上的单位取值。于是 $\nu$ 在 $w$ 平凡，$\nu+\nu^c$ 经 Artin 对应在 $w$ 给出 $\chi$。对 $p$ 上方的单位，$p$ 与 $q-1$ 互素，结合温和性和阶除 $p$，使指定角色在这些单位上平凡。对共轭固定的位点，其范数不是素数，故 Grunwald 的单位匹配也给平凡。由局部 Artin 的单位与惯性对应，$\nu+\nu^c$ 在两类位点均不分歧。$x_0$ 的非平凡值让 $w$ 处的分解群像为全 $p$ 阶群。扩张步定理给 $p$ 次扩张，故 $w$ 上方只有一位。上方位因 $w\ne\bar w$ 也分裂。取被 $A$ 支配的上方位。共轭固定位置的不分歧性使扩张继承所需的 Weil 数据。 [Grunwald 延拓](/proof/notes?file=src%2FLib%2FClassField%2FGrunwald%2FGrunwald.lean#l19-grunwald) · [固定域的扩张步条件](/proof/notes?file=src%2FLib%2FGaloisRep%2FMain%2FAttachedDeterminant.lean#l63-isstep_stepfield) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FAttachedDeterminant.lean&view=source&end=115#L90)

### L124 exists_quadratic_step

给定 $n>0$，令 $k=|\mathcal O_E/(4)|$、$R=4n(2n)^k$，写 $R=2^j b$，$b$ 奇。置 $C=1+b(2+8b)$。因 $C$ 为奇数且与 $b$ 互素，取充分大的素数 $q$ 满足 $Cq\equiv-1\pmod R$，并大于 $C$、$n$ 与绝对不同理想范数的乘积。令 $D=Cq$，则 $D\equiv3\pmod4$、$q\equiv1\pmod4$，所以 $q=s^2+t^2$。稳定不分歧性给整数 $i,\omega$，满足 $i^2=-1$、$\omega+\bar\omega=1$、$\omega\bar\omega=2$。令 $\alpha=(1+2b\omega)(s+ti)$，相乘取共轭得 $\alpha\bar\alpha=D$。在各 $w\mid n$ 的 $k$ 次素理想幂上用中国剩余定理选 $s_0$，在每对共轭位依固定次序分别指定 $\alpha$ 与 $1$，共轭固定处指定 $1$。令 $t_0=s_0\bar s_0$，若 $s_0=0$ 则改取 $t_0=1$。在不同的共轭位对上分别用 $u=i$ 或 $u=\bar\alpha$，得到 $1-\alpha t_0u^2\in w^k$，用到 $D\equiv-1\pmod{w^k}$。若 $w=\bar w$，则 $\alpha t_0$ 是局部单位。该位不能在 $2$ 上方，否则 $\omega\bar\omega=2$ 且 $\omega+\bar\omega=1$ 与共轭固定相矛盾。 [稳定不分歧性给出的整数](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FCoprimeValuation.lean#l235-stablyunramexists_i_c%E2%82%80)

在 $\Omega$ 中取 $b_0^2=\alpha t_0$。令 $\chi$ 记录 Galois 元在 $b_0$ 上的符号，分别记为 $0$ 和 $1/2$，这是连续加法角色。置 $y=(i/t_0)b_0\overline{b_0}$，则 $y^2=-D$，且固定 $y$ 当且仅当位于 $\ker(\chi+\chi^c)$。设 $1-xu^2\in w^k$ 且 $c^2=x$。如果分解群元素翻转 $c$，则 $1+cu$ 和 $1-cu$ 有相同赋值。它们的和为 $2$，积为 $1-xu^2$，故 $4\in w^k$。此时 $|\mathcal O_E/w|^k>k=|\mathcal O_E/(4)|$，与整除关系矛盾。因 $R$ 整除 $D+1$，把判据用于 $y$，知 $2n$ 上方的分解群固定 $y$。对 $b_0$，把判据用于上面的显式近似平方情形，而在共轭固定的奇特征位，惯性固定局部单位的平方根。记 $N=\ker(\chi+\chi^c)\cap\ker\chi$。于是 $n$ 上方的分解群落在 $\ker(\chi+\chi^c)$，惯性落在 $N$，而分裂位点的整个分解群也落在 $N$。

取 $q$ 上方素位 $P$。由 $q$ 的大小选择，它不整除 $C$，且在 $E$ 中不分歧，因此 $D$ 在 $P$ 的赋值阶为一。可取惯性元翻转 $y$，故 $\chi+\chi^c\ne0$。该角色在 $2$ 上方不分歧，扩张步定理由此给出二次步。$y$ 把 $\mathbb Q(\sqrt{-D})$ 嵌入固定域。对整数元 $c_0=(1+y)/2$，有 $c_0(1-c_0)=(D+1)/4$，在 $n$ 上方的素位中为零。相应位点含 $c_0$ 或 $c_0-1$，且所含的元素与其共轭之和为 $1$ 或 $-1$，得到分裂且避开判别式的条件。最后取范数界 $P.q$。$P$ 的惯性元与共轭位的共轭惯性元在 $(\chi,\chi^c)$ 的二元符号商中给不同坐标的两个生成元。任一包含这些惯性的子群 $H$ 均映满此商，所以可取 $h\in H$ 将任意 $g$ 调整至 $gh\in N$。 [分裂且避开判别式的条件](/proof/notes?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean#l26-issplitprimetodisc) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FAttachedDeterminant.lean&view=source&end=194#L124)

### L202 IsWeakBaseChange.exists_attached_descent

令 $L=\operatorname{stepField}(\chi)$，$N=\ker(\chi+\chi^c)\cap\ker\chi$。限制映射是开嵌入，而 $N$ 在扩张域的 Galois 群中正规，所以 $r'|_N$ 连续且迹非退化。在大多数 Frobenius 滤子中去掉有限分歧位、弱基变换例外位及两个系统的坏位。若剩余的 Frobenius 落入 $N$，该处分解群由惯性及 Frobenius 落入 $N$，因此在 $L/E$ 全分裂且局部扭转角色平凡。弱基变换匹配 Hecke 算子，非零本征向量所给标量相同，故整个 Hecke 多项式相同。沿开嵌入传递 Frobenius 估计，得到 $r'|_N$ 附着于 $P$。任一附着于 $P$ 的 $r$ 在 $N$ 上有相同的迹，故两限制由固定交织矩阵共轭。在开子群 $N$ 上用互逆交织矩阵下降有限型和跳数，并对 $N$ 上元素下降局部消去条件。跳数重标号按上方 CM 型的限制条件进行。矩阵共轭还给出 $N$ 上的行列式相等。 [迹相等给出共轭](/proof/notes?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean#l144-istracenondegexists_conj_of_trace_eq) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FAttachedDeterminant.lean&view=source&end=232#L202)

### L241 Attached.exists_det_eq_avatar

对有限 idèle $x$，用标量平移 $z(x)=(x/\bar x)I$。由非零特征向量 $f$，所有在 $f$ 上按数乘作用的 $z(x)$ 所给标量唯一，构成其定义子群上的乘法特征。用 exists_monoidHom_extend 将它延拓到所有有限 idèle。形式的开右稳定子使所得特征的核开。对于主 idèle，将该中心平移改写成有理点的左作用，按 $f$ 的变换律及 schur_smul 算出无穷型；选代数化权 $-2\binom{|n|}{2}$。得到每个嵌入的指数为
$\pm\bigl(|n|\kappa_2+\sum_{0\le i<|n|}i\kappa_1(i)\bigr)-\binom{|n|}{2}$，符号由是否属于所选 CM 型决定。

在分裂位置，$z$ 对局部 idèle 正是 atSplit 的标量矩阵。单位的公式由该特征在有效作用子群上的定义得到。均匀化元的公式用 heckeSplit_dual 与 heckeGL_zero，将特征多项式常数项识别成标量平移的特征值和符号因子。故在 mostFrobenii 上，avatar 的值与 $\iota((-1)^{|n|}P_w(0))$ 最终相同。由附随表示的系数趋近及 avatar 的 Frobenius 趋近，用极限唯一性得到任意 $g$ 上的行列式公式。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FAttachedDeterminant.lean&view=source&end=276#L241)
