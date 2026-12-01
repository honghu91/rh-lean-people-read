# 半单矩阵代数、迹及限制

### L20 PiMat

PiMat 是有限直积 $\prod_i M_{d_i}(k)$，其 $i$ 分量为按 $\operatorname{Fin}(d_i)$ 编号的方阵。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean&view=source#L20)

### L24 blockDiagonalAlgHom

把矩阵族送到依各指标排列的分块对角矩阵。逐块计算表明分块对角化保持加法、乘法和单位，且常数标量矩阵送为同一标量的全体对角矩阵，故是 $R$ 代数同态。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean&view=source&end=26#L24)

### L30 piMatrixUnit

$\mathrm{piMatrixUnit}(i,a,b)$ 仅在因子 $i$ 的 $(a,b)$ 处有值 $1$，其余为零。省去行列指标时使用 $a=b=0$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean&view=source#L30)

### L32 sum_piMatrixUnit

在每个分量 $i$，其他分量的单位矩阵元投影为零，而 $\sum_a E_{aa}$ 是该分量的单位矩阵。逐分量即得整个直积的单位。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean&view=source&end=33#L32)

### L38 trace_of_idempotent

把幂等矩阵 $p$ 视为线性映射，它是到自身像的投影。投影的迹等于像的维数，矩阵和相应线性映射的迹相等，故 $\operatorname{tr}p=\operatorname{rank}p$ 在 $k$ 中成立。特征零使自然数嵌入 $k$ 单射，因此迹为零等价于秩为零，后者等价于像为零，也就是 $p=0$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean&view=source&end=39#L38)

### L44 isIdempotentElem_map_piMatrixUnit

矩阵元 $E^i_{00}$ 的平方为自身。代数同态保持乘法，故其像幂等（IsIdempotentElem.map）。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean&view=source&end=45#L44)

### L48 IsTraceNondeg.of_span_piMat

设 $s(G)$ 张成直积矩阵代数，且 $f'(s(g))=r(g)$。若 $x$ 在 $r(G)$ 的线性张成中并满足 $\operatorname{tr}(x r(g))=0$ 对所有 $g$ 成立，利用 $f'$ 的像包含这些矩阵，写 $x=f'(a)$。半单性给出幂等元 $c$，使 $a,c$ 生成相同的左理想，因此可写 $c=ba$ 和 $a=dc$。由张成性把迹等式延到所有 $\operatorname{tr}(x f'(z))=0$。取 $z=b$，迹的循环性给 $\operatorname{tr}(f'(c))=\operatorname{tr}(x f'(b))=0$。因为 $f'(c)$ 幂等，它必为零，再用 $a=dc$ 得 $x=0$。 [幂等矩阵的迹与秩](/proof/notes?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean#l38-trace_of_idempotent) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean&view=source&end=53#L48)

### L55 exists_rep_of_trace

设 $s(G)$ 张成直积矩阵代数。给定循环线性形式 $\tau$，并假定 $\tau(1)=|n|$、每个 $\tau(E^i_{00})$ 都是自然数的像。令 $m_i\in\mathbb N$ 满足 $\tau(E^i_{00})=m_i$。把 $\tau(ab)=\tau(ba)$ 用于 $E^i_{a0},E^i_{0b}$，得 $\tau(E^i_{ab})$ 在 $a=b$ 时为 $m_i$，否则为零。矩阵单位构成基，故 $\tau=\sum_i m_i\operatorname{tr}_i$。用每个第 $i$ 块的 $m_i$ 份拷贝组成分块对角代数同态。由单位元的迹和特征零，总维数 $\sum_i m_i d_i$ 等于 $|n|$，故可重编号为 $n$。与 $s$ 复合后，群元素及其逆映成互逆矩阵，得到所求表示。其迹即 $\tau$ 在 $s(G)$ 上的值，并由上一引理得到迹非退化性。 [张成矩阵代数给迹非退化](/proof/notes?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean#l48-istracenondegof_span_pimat) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean&view=source&end=64#L55)

### L68 intertwiner

给定矩阵族 $U_i$，交织矩阵定义为 $\sum_i\sum_a f(E^i_{a0})U_i f'(E^i_{0a})$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean&view=source&end=69#L68)

### L75 intertwiner_mul_piMatrixUnit

用矩阵元乘法 $E^j_{uv}E^i_{ab}=\delta_{ij}\delta_{va}E^i_{ub}$（不匹配时为零）。右乘 $f'(E^i_{ab})$ 时仅保留第 $i$ 块中指标为 $a$ 的项，结果为 $f(E^i_{a0})U_i f'(E^i_{0b})$。左乘 $f(E^i_{ab})$ 时仅保留第 $i$ 块中指标为 $b$ 的项，结果相同。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean&view=source&end=79#L75)

### L81 mul_intertwiner

任意 $z$ 按各分量的矩阵元基展开。两边关于 $z$ 都 $k$ 线性，而 intertwiner_mul_piMatrixUnit 证明在每个基元上相等，故在 $z$ 上相等。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean&view=source&end=83#L81)

### L85 exists_piMat_retract

写 $A_i=f(E^i_{00}),B_i=f'(E^i_{00})$。由给定秩不等式，取单射 $J_i\colon\operatorname{im}B_i\to\operatorname{im}A_i$。由向量空间的投射性，把 $J_i$ 沿 $A_i\colon k^N\twoheadrightarrow\operatorname{im}A_i$ 提升成 $U_i\colon\operatorname{im}B_i\to k^N$。另选注入 $J_i$ 到 $k^N$ 后的线性左逆 $L_i\colon k^N\to\operatorname{im}B_i$。取 $P$ 为由 $U_iB_i$ 构造的交织矩阵，$Q$ 为交换 $f,f'$ 后由 $L_i$（值嵌入 $k^n$）构造的交织矩阵。由 mul_intertwiner，$P$ 满足所求交换式。

在 $QP$ 的每项用 intertwiner_mul_piMatrixUnit 把 $Q f(E^i_{a0})$ 换为 $f'(E^i_{a0})L_i A_i$，再用 $A_i U_i=J_i$ 与 $L_iJ_i=1$。$B_i$ 作用在 $f'(E^i_{0a})$ 的像上为恒等，故此项为 $f'(E^i_{aa})$。对 $i,a$ 求和，用 sum_piMatrixUnit 得 $QP=1$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean&view=source&end=94#L85)

### L100 HasSemiprimeSpan

HasSemiprimeSpan 要求对每个属于 $\rho(G)$ 的 $k$ 线性张成的 $x$，若 $x\rho(g)x=0$ 对所有 $g$ 成立，则 $x=0$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean&view=source#L100)

### L105 exists_wedderburn

令 $A$ 为 $\rho(f(H))$ 生成的 $k$ 子代数。因为该像已含一且乘法封闭，$A$ 的底线性子空间就是像的张成。它包含在 $B$ 中，故有限维。$f(H)$ 正规，故每个 $\rho(g)$ 的共轭及逆共轭都保持 $A$。

若 $A$ 的 Jacobson 根基 $J$ 非零，有限维性给出 $J$ 内一个极小非零左理想 $L$。由 Nakayama 的严格包含引理，$JL\subsetneq L$，故由 $L$ 的极小性有 $JL=0$。任取 $x\in L$。共轭保持根基，故 $\rho(g)^{-1}x\rho(g)\in J$，从而 $\rho(g)^{-1}x\rho(g)x=0$。左乘 $\rho(g)$，得到 $x\rho(g)x=0$，对每个 $g$ 都成立。$x$ 属于 $\rho(G)$ 的张成，HasSemiprimeSpan 迫使 $x=0$，与 $L$ 非零矛盾。

由 isSemisimpleRing_iff_jacobson，$A$ 半单。用 exists_algEquiv_pi_matrix_of_isAlgClosed 将它同构到 $k$ 上的有限矩阵代数直积，各块大小非零。把 $\rho\circ f$ 限值到 $A$ 后沿同构映入直积，得到 $s$，其像张成直积。把同构的逆接 $A\hookrightarrow B$ 得到 $F$，它单射，故每个非零矩阵元 $E^i_{00}$ 的像非零，并且 $F(s(g))=\rho(f(g))$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean&view=source&end=122#L105)

### L127 IsTraceNondeg.hasSemiprimeSpan

设 $x$ 属于 $r(G)$ 的张成，且 $x r(g)x=0$ 对所有 $g$。则 $(x r(g))^2=0$，由 Matrix.isNilpotent_trace_of_isNilpotent，$\operatorname{tr}(x r(g))=0$。用 IsTraceNondeg 即得 $x=0$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean&view=source&end=129#L127)

### L134 IsTraceNondeg.comp

在代数闭的特征零域上，设矩阵表示 $r$ 的迹配对非退化，且 $f(H)$ 正规。由迹非退化得到半素张成。用 Wedderburn 分解将 $r\circ f$ 写成 $F\circ s$，其中 $s(H)$ 张成有限矩阵代数的直积。对这个分解应用矩阵代数的迹非退化引理即可。 [正规限制的矩阵代数分解](/proof/notes?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean#l105-exists_wedderburn) · [矩阵代数的迹非退化](/proof/notes?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean#l48-istracenondegof_span_pimat) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean&view=source&end=137#L134)

### L144 IsTraceNondeg.exists_conj_of_trace_eq

设 $k$ 代数闭且特征零，$B$ 有限维，$r$ 迹非退化，$\rho$ 有半素张成，且 $r(g)$ 与 $\phi(\rho(g))$ 的迹处处相同。考察 $M_n(k)\times B$ 中的配对群像 $(r(g),\rho(g))$。它的张成投影到两个像的张成，两分量均满足半素条件，故配对张成也满足。用群上的恒等映射应用 Wedderburn 分解，得到共同矩阵代数直积、张成它的群像 $s$，及两个矩阵代数映射 $f_1,f_2$，分别在 $s(g)$ 给出 $r(g)$ 和 $\phi(\rho(g))$。

两种迹在 $s(g)$ 上相同，故在线性张成的整个直积上相同。对每个 $E^i_{00}$，两个像都是幂等元，故迹相等在特征零下给出秩相等。交织矩阵引理给出 $P,Q$，满足 $QP=1$ 且对所有直积元素 $z$ 有 $f_1(z)P=Pf_2(z)$。因为 $P,Q$ 同为有限方阵，亦有 $PQ=1$，所以 $P$ 可逆。取 $z=s(g)$ 即得两个表示的共轭关系。 [由秩比较构造交织映射](/proof/notes?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean#l85-exists_pimat_retract) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean&view=source&end=153#L144)

### L159 IsTraceNondeg.continuous_of_trace

在有限维空间 $V=\operatorname{span}_k r(G)$ 上，令 $\lambda_a(x)=\operatorname{tr}(x r(a))$。迹非退化性说明所有 $\lambda_a$ 的核的交为零，因此包含于任意坐标泛函的核。由 FiniteDimensional.mem_span_of_iInf_ker_le_ker，每个矩阵坐标泛函限制于 $V$ 后是有限多个 $\lambda_a$ 的线性组合。对 $x=r(g)$，$\lambda_a(r(g))=\operatorname{tr}(r(ga))$，因右平移和题给迹函数连续而连续。线性组合仍连续，故每个矩阵坐标连续。由 continuous_matrix，再用 Continuous.of_coeHom_comp 将矩阵值连续性传给群同态 $r$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean&view=source&end=165#L159)
