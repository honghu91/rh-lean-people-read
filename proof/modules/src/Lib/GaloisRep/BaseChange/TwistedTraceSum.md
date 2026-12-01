# 局部 Hecke 算子族与扭曲迹展开

### L18 IsLocalRetraction

IsLocalRetraction 有三个条件。$a$ 的所有值支撑在 $S$ 与其共轭处，$r\circ a$ 是恒等映射，且 $r$ 的核恰是各 $S$ 处分量为一的子群。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FTwistedTraceSum.lean&view=source#L18)

### L28 exists_commuting_hecke_family

设 $a,r$ 满足局部收缩条件，$L=r^{-1}(L_0)\cap B\cap C$，且 $a(A)\subseteq B\cap C$。记 $\rho=\pi\circ a$，$V$ 为 $\rho$ 的 $L_0$ 不动空间，$W_1$ 为 $\pi$ 的 $\mathrm{trivialOn}(S)\cap L$ 不动空间。由 $r\circ a=1$ 得 $a(L_0)\subseteq L$，所以 $\pi^L\subseteq V\cap W_1$。反之每个 $k\in L$ 写成 $(k a(r(k))^{-1})a(r(k))$，两因子分别在 $L\cap\ker r$ 和 $a(L_0)$ 中，故 $V\cap W_1\subseteq\pi^L$。支撑在 $S\cup\bar S$ 的元素与 $\mathrm{trivialOn}(S)$ 交换，故 $\rho(g)$ 保持 $W_1$。各分裂位 $u_x$ 在上述支撑外，所以 $\rho(g)$ 也与对应的球面算子交换。 [局部收缩条件](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FTwistedTraceSum.lean#l18-islocalretraction) · [球面算子与局部平凡元交换](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean#l51-heckesplit_comm_of_trivialon)

因 $F_j$ 在 $L_0$ 下双不变，$D_j$ 保持 $V$。它是 $\rho(g)$ 的有限加权和，故也保持 $W_1$。$L$ 包含各 $u_x$ 处的球面子群且 $L\le K_f$，所以球面算子 $T_{\mathrm{inr}(x,i)}$ 保持 $\pi^L$。将两类算子限制到这个空间，得算子族 $A$。两个 $D$ 的交换由它们在 $V$ 上交换的假设得到，混合交换由球面算子与每个 $\rho(g)$ 交换得到。两个球面算子作用于在对应球面子群下不动的向量，所以也交换。 [球面算子保持层级不动空间](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean#l87-heckesplit_mem_levelspace)

定义 $R(k,t,\varphi)$ 为存在算子 $T_0$，使 $t=A_{\mathrm{inl}\,k}T_0$，且每个 $A_{\mathrm{inl}\,i}T_0$ 都由 $F_i\circ r\cdot(\varphi\,1_C)$ 表示。取 $T_0=1,\varphi=1_B$ 得初值。恒等算子对应 $1_L$，对 $L_0$ 的右陪集代表 $q$，$a(q)^{-1}g\in L$ 等价于 $q^{-1}r(g)\in L_0$ 且 $g\in B\cap C$，故 Hecke 复合公式给出 $F_i\circ r\cdot1_B1_C$。定义直接给出 $t$ 的表示函数。若 $D_iD_k=D_j$ 在 $V$ 上成立，则限制后 $A_{\mathrm{inl}\,i}t=A_{\mathrm{inl}\,j}T_0$，仍用 $T_0$。若球面算子的局部支撑子群包含于 $C$，其中元素左平移保持 $1_C$，并且因支撑与 $S$ 及其共轭不交而属于 $\ker r$，故也保持 $F_i\circ r$。由球面算子的等变性和 Hecke 复合公式，复合球面算子只需把 $\varphi$ 换成其左平移球面算子像。用交换性把球面算子与 $T_0$ 复合作为新见证。 [Hecke 算子复合的表示函数](/proof/notes?file=src%2FLib%2FGaloisRep%2FMain%2FHeckeOperatorOfFunction.lean#l47-isoperatorofheckefun_mul) · [球面算子的等变性](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FSphericalHecke.lean#l47-map_heckesplit) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FTwistedTraceSum.lean&view=source&end=60#L28)

### L62 isLocalRetraction_atSplit

分裂位的局部嵌入 atSplit 把矩阵放在原位，在共轭位放其共轭转置的逆，在其他处置一。取原位的分量是其左逆，且取分量映射的核是该位的 trivialOn。对 $w$ 和其唯一上方位 $u$ 分别使用这些性质。由共轭与限制交换，$\{w,\bar w\}$ 的上方恰是 $\{u,\bar u\}$。这两处分量互相由共轭转置和取逆给出，而这两操作保持整数矩阵单位群。故上方这两处的最大紧条件等价于只在 $u$ 检验 intGL，得到所述逆像。 [分裂位的局部嵌入](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l152-atsplit) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FTwistedTraceSum.lean&view=source&end=66#L62)

### L68 Gf.supportedOn_le_trivialOn

若 $g$ 支撑在 $S\cup\bar S$，则题设使每个 $T$ 中有限处都在这个并集之外，故 $g$ 在 $T$ 的每处分量为一。这正是 trivialOn 的条件。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FTwistedTraceSum.lean&view=source&end=69#L68)

### L71 exists_remaining_places

取 $Y=((S\cup T)\cup\overline{S\cup T})^c$。该集对共轭封闭。$T$ 与 $S$ 及其共轭不交，故按 placesAbove 的定义，$\mathrm{placesAbove}(T)$ 与 $\mathrm{placesAbove}(Y)$ 不交，且并集是 $\mathrm{placesAbove}(S)$ 的补集。逐处的指示值为零或一，两个幂等元乘积为零，和为 $1-\mathrm{idem}(\mathrm{placesAbove}(S))$。支撑在第一块的元素在第二块分量为一，因此满足第二块的局部水平条件。第一块各处的水平按假设为最大紧子群，所以补集的水平是两块局部水平子群的交。 [上方位点集合包含共轭](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FBaseChangePlaces.lean#l111-placesabove) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FTwistedTraceSum.lean&view=source&end=78#L71)

### L85 Space.isSampleTotal_twisted_trace

设 $L\le K\le K_f$，$L$ 开且被 $\sigma$ 保持。有限型从 $K_f$ 传到开子群 $K,L$，其中 $K$ 开由 $L\le K$ 得到。取 $c=[K:L]$，其有限且正，因为 $K$ 紧而 $L$ 开。映射 $\psi\mapsto s\circ\psi\circ\sigma^{-1}$ 仍光滑，因为 $\sigma^{-1}$ 连续且是群同构。$j(\tau\gamma)=\sigma(j\gamma)$ 与 $s\rho(\gamma)=\rho(\tau\gamma)s$ 给出有理点变换律。$\sigma(L)=L$ 使映射保持 $L$ 不动空间。 [开子群上的有限型](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l99-hasfinitetypeof_le)

令 $x$ 遍历 $\Gamma\backslash G_f/L$ 的代表，赋权 $w_x=1/|\operatorname{Aut}_L(x)|$。给定算子 $T$ 的表示函数 $\varphi$，只保留迹项 $F(x,\gamma)=\varphi(x^{-1}j(\gamma)\sigma(x))\operatorname{tr}(\rho(\gamma)s)$ 非零的样本 $(x,\gamma)$。函数 $\varphi$ 只在有限多个右 $L$ 陪集支撑。每个此类陪集的 $\gamma$ 原像由有限传送集合描述，故样本有限。应用带权迹公式：在同一双陪集内，$L$ 级传送计数等于稳定子阶，乘 $w_x$ 后为一。将 $T$ 写成群代数的有限和，公式给出 $\varphi(x^{-1}\sigma(j(\gamma))\sigma(x))\operatorname{tr}(s\rho(\gamma))$ 的加权和。由相容恒等式把 $\gamma$ 换成 $\tau(\gamma)$，即得 $F(x,\gamma)$ 的加权和。 [带权迹公式](/proof/notes?file=src%2FLib%2FShimura%2FTraceFormula%2FTraceFormula.lean#l15-trace_eq_weighted_sum) · [传送集合的计数](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l64-exists_transporter)

对 $q=(y,\delta)$ 满足 IsSampleTotal 的非零条件，固定 $x$，把从 $x$ 到 $y$ 的 $K$ 级传送集合按值 $g^{-1}\delta\tau(g)$ 分组。每组对应的点都在样本支持中，因为每个有传送者的点的迹项须非零。重新合计得到总权 $\sum_x w_x|\{g:y^{-1}j(g)x\in K\}|$。若改用 $K$ 级代表，同类中传送集合的基数恰好抵消稳定子倒数权，故和为一。换层公式将 $L$ 级的和变为该和的 $[K:L]=c$ 倍。此即样本的总权条件。 [样本总权的定义](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FSmoothMatrices.lean#l68-issampletotal) · [类和的换层公式](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l123-classsum_eq_relindex_smul) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FBaseChange%2FTwistedTraceSum.lean&view=source&end=117#L85)
