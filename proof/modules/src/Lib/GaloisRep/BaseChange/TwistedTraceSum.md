# 局部 Hecke 算子族与扭曲迹展开

### L18 IsLocalRetraction

IsLocalRetraction 有三个条件。$a$ 的所有值支撑在 $S$ 与其共轭处，$r\circ a$ 是恒等映射，且 $r$ 的核恰是各 $S$ 处分量为一的子群。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FTwistedTraceSum.lean&view=source#L18)

### L28 exists_commuting_hecke_family

记 $\rho=\pi\circ a$，$V$ 指底层表示空间中关于 $\rho$ 的 $L_0$ 不动模，$W_1$ 指关于 $\pi$ 的 $\mathrm{trivialOn}(S)\cap L$ 不动模。由 $r\circ a=1$ 且 $a(A)\subseteq B\cap C$，$a(L_0)\subseteq L$，故 $\pi^L\subseteq V\cap W_1$。反之每个 $k\in L$ 写作 $(k a(r(k))^{-1})a(r(k))$，第一因子在 $L\cap\ker r$，第二因子在 $a(L_0)$。因此 $V\cap W_1\subseteq\pi^L$。因支撑于 $S\cup\bar S$ 的元素与 $\mathrm{trivialOn}(S)$ 交换，$\rho(g)$ 保持 $W_1$。而各 $u_x$ 在这些支撑处外，故 $\rho(g)$ 也与对应的球面算子交换（heckeSplit_comm_of_trivialOn）。

$L_0$ 的双不变性使 $D_j$ 保持 $V$。它是 $\rho(g)$ 的有限加权和，因而也保持 $W_1$。在 $u_x$ 处，$\pi^L$ 中元素球面不动，且 $L\le K_f$。由 heckeSplit_mem_levelSpace，$T_{\mathrm{inr}(x,i)}$ 保持 $\pi^L$。因此所有算子可限制为 $A$。两个 $D$ 的交换来自假设。混合交换来自上述与 $\rho(g)$ 的交换以及 map_heckeFun。两个球面算子用 heckeSplit_comm，并用 $\pi^L$ 中向量在相应球面子群下不动。

定义 $R(k,t,\varphi)$ 为存在算子 $T_0$ 使 $t=A_{\mathrm{inl}\,k}T_0$，且每个 $A_{\mathrm{inl}\,i}T_0$ 都以 $F_i\circ r\cdot(\varphi\,1_C)$ 表示。取 $T_0=1,\varphi=1_B$ 得初值。恒等算子对应 $1_L$，对 $L_0$ 的右陪集代表 $q$，$a(q)^{-1}g\in L$ 等价于 $q^{-1}r(g)\in L_0$ 且 $g\in B\cap C$，故 IsOperatorOf.heckeFun_mul 计算的函数是 $F_i\circ r\cdot1_B1_C$。定义立即给出对 $t$ 的所需表示。若 $D_iD_k=D_j$ 在 $V$ 上成立，则限制后 $A_{\mathrm{inl}\,i}t=A_{\mathrm{inl}\,j}T_0$，仍用 $T_0$。若球面算子的局部支撑子群包含于 $C$，该子群的左平移保持 $1_C$，且因有限处不交而包含于 $\ker r$，也保持 $F_i\circ r$。由 map_heckeSplit 和 IsOperatorOf.heckeFun_mul，复合球面算子只把 $\varphi$ 换成它的左平移球面算子像。借已证交换性，把球面算子与 $T_0$ 复合便给出新的见证。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FTwistedTraceSum.lean&view=source&end=60#L28)

### L62 isLocalRetraction_atSplit

atSplit 将矩阵放在分裂处，并在共轭处放由酉关系确定的共轭转置的逆，在其他处为一。atPlace_atSplit 表明取原处的分量是其左逆，且 atPlace 的核按定义为该处的 trivialOn。对 $w$ 和 $u$ 分别使用这些性质。由上方处的唯一性以及 below_star，$\{w,\bar w\}$ 的上方恰为 $\{u,\bar u\}$。酉关系把 $u$ 分量与 $\bar u$ 分量互定，局部共轭与取逆保持整数矩阵单位群。因此在这两个处取最大水平等价于只检验 $u$ 处的 intGL，得到所述逆像。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FTwistedTraceSum.lean&view=source&end=66#L62)

### L68 Gf.supportedOn_le_trivialOn

若 $g$ 支撑在 $S\cup\bar S$，则题设使每个 $T$ 中有限处都在这个并集之外，故 $g$ 在 $T$ 的每处分量为一。这正是 trivialOn 的条件。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FTwistedTraceSum.lean&view=source&end=69#L68)

### L71 exists_remaining_places

取 $Y=((S\cup T)\cup\overline{S\cup T})^c$。该集对共轭封闭。由于 $T$ 与 $S$ 及其共轭不交，上方的两块 $\mathrm{placesAbove}(T)$ 与 $\mathrm{placesAbove}(Y)$ 不交，且并集恰是 $\mathrm{placesAbove}(S)$ 的补集。逐处分量为零或一，所以前两块的指示幂等元乘积为零，和为 $1-\mathrm{idem}(\mathrm{placesAbove}(S))$。支撑在第一块的元素在第二块分量为一，故满足后者的每个局部水平条件。最后对不交并集逐处检验水平，恰是分别检验两块，给出水平子群的交等式。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FTwistedTraceSum.lean&view=source&end=78#L71)

### L85 Space.isSampleTotal_twisted_trace

有限类型从 $K_f$ 传到其中的开子群 $K,L$，其中 $K$ 开由 $L$ 开和 $L\le K$。取 $c=[K:L]$，紧性与开性使指数有限且非零。映射 $\psi\mapsto s\circ\psi\circ\sigma^{-1}$ 仍光滑，因为 $\sigma^{-1}$ 连续且为群同构。$j(\tau\gamma)=\sigma(j\gamma)$ 与 $s\rho(\gamma)=\rho(\tau\gamma)s$ 给出新的函数仍有正确的有理点变换律。$\sigma(L)=L$ 使它也保持 $L$ 不动空间。

以 $x$ 遍历 $\Gamma\backslash G_f/L$ 的代表，赋权 $w_x=1/|\operatorname{Aut}_L(x)|$。对每个 $x$，$\gamma$ 只取使题给迹项非零者。由 IsOperatorOf，$\varphi$ 只在有限多个右 $L$ 陪集支撑。每个这样的陪集的 $\gamma$ 原像包含于由 exists_transporter 给出的有限传送集合，所以样本有限。trace_eq_weighted_sum 在 $L$ 不动函数空间上的假设由 $L$ 级传送者计数给出：同一双陪集内计数为稳定子的阶，乘 $w_x$ 后为一。在该公式中用 IsOperatorOf 将 $T$ 写成群环算子，再以双射 $\tau$ 重编号有理点，得到迹是题给各项乘 $w_x$ 的有限和。

对 $q=(y,\delta)$ 满足 IsSampleTotal 的非零条件，固定 $x$ 并把从 $x$ 到 $y$ 的 $K$ 级传送集合按值 $g^{-1}\delta\tau(g)$ 分组。每组都在上述支持中，因为该条件要求任一存在传送者的点的迹项非零。于是加权传送计数是 $\sum_x w_x|\{g:y^{-1}j(g)x\in K\}|$。由 classSum_eq_relIndex_smul 及传送集合的计数，此和等于 $[K:L]=c$。这与迹的样本和共同给出 IsSampleTotal。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FTwistedTraceSum.lean&view=source&end=117#L85)
