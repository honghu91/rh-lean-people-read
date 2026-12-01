# 伪特征标、迹的极限与纤维求和

### L24 twistByChar

定义扭转为 $g\mapsto\mu(g)R(g)$。单位标量矩阵与所有矩阵交换，由 $\mu,R$ 的乘法律得新映射的乘法律，单位元的像仍是单位矩阵。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean&view=source&end=25#L24)

### L27 IsTraceNondeg.twist

$\mu(g)$ 是非零标量，故扭转前后的像张成同一子空间。若 $\operatorname{tr}(x\mu(g)R(g))=0$ 对所有 $g$ 成立，消去 $\mu(g)$ 得 $\operatorname{tr}(xR(g))=0$，由原迹形式的非退化性得 $x=0$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean&view=source&end=28#L27)

### L33 IsTraceNondeg.exists_cancel_chars

设 $k$ 代数闭且特征零。两表示 $r_i$ 都迹非退化，维数为 $\#n+\#t$，并满足 $\operatorname{tr}r_i(g)=T(g)+\sum_j\psi_{ij}(g)$。假定两组标量字符不相交。把所有 $r_i$ 和 $\psi_{ij}$ 组成积代数 $\prod_{i=0,1}(M_m(k)\times k^t)$ 中的群像 $\rho$。若张成内的 $x$ 满足 $x\rho(g)x=0$ 对所有 $g$ 成立，矩阵分量因迹非退化给出的半素性而为零，标量分量在单位元处的平方也为零，因此 $x=0$。用 Wedderburn 分解写 $\rho=F\circ s$，其中 $s(G)$ 张成有限矩阵代数直积。令 $\tau_i$ 取 $F$ 的第 $i$ 组矩阵迹减该组标量之和。两 $\tau_i$ 在 $s(G)$ 上按对应的群元素都给出 $T$，由线性性知它们相等。迹的循环性和标量的交换性给 $\tau_0(xy)=\tau_0(yx)$。 [半素张成的 Wedderburn 分解](/proof/notes?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean#l105-exists_wedderburn)

取任一块的对角矩阵单位 $e=E_{00}$。若 $\tau_0(e)$ 不是自然数的像，则每组 $i$ 的某个标量分量 $j_i$ 在 $e$ 上非零。否则 $\tau_i(e)$ 是一个幂等矩阵的迹，等于其秩。非零的标量幂等值必为 $1$。由 $e\,s(g)\,e=(s(g)_{00})e$，取各组所选标量分量得两个字符均为 $g\mapsto s(g)_{00}$，与两组字符不相交矛盾。故每个这样的 $e$ 上，$\tau_0(e)$ 都是自然数的像。又 $\tau_0(1)=\#m-\#t=\#n$，于是从循环迹形式构造出指定维数的迹非退化表示，其迹在 $g$ 处为 $\tau_0(s(g))=T(g)$。 [从循环迹形式构造表示](/proof/notes?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean#l55-exists_rep_of_trace) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean&view=source&end=49#L33)

### L57 det_aeval_neg_eq_prod_roots

在代数闭域上，多项式由常数及线性因子相乘得到。固定 $A$，所求恒等式对多项式乘积封闭，因为求值和行列式均乘法性，根上的有限乘积也是如此。常数多项式给出 $c^{\#n}$，用特征多项式的根数为 $\#n$。对 $q=X-r$，左侧为 $\det((-r)I-A)=\chi_A(-r)$，右侧为 $\prod_\lambda(-r-\lambda)$，由特征多项式的首一分解相等。于是按 splits 所给的乘法生成性得结论。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean&view=source&end=60#L57)

### L62 trace_pow_eq_sum_roots

将 det_aeval_neg_eq_prod_roots 用于多项式 $q(X)=u-(-X)^m$，对每个 $u\in k$ 得 $\chi_{A^m}(u)=\prod_\lambda(u-\lambda^m)$。由多项式函数外延性得到特征多项式的因式分解，故根的多重集为 $\lambda^m$ 的多重集。再用 trace_eq_sum_roots_charpoly。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean&view=source&end=65#L62)

### L70 charpoly_eq_mul_of_trace_pow_add

设域代数闭且特征零，并假定 $\operatorname{tr}(A^m)=\operatorname{tr}(B^m)+\sum_e\alpha_e^m$ 对所有 $m\ge0$ 成立。令 $U$ 为 $A$ 的特征根重集，$V$ 为 $B$ 的特征根与各 $\alpha_e$ 合成的重集。矩阵幂的迹公式给两重集相同的幂和。将重集写成各个 $x\in k$ 的有限支撑重数，得关于互异函数 $m\mapsto x^m$ 的有限线性关系。它们是从加法幺半群 $\mathbf N$ 到域的乘法幺半群的互异同态，因而线性无关。特征零使重数的自然数嵌入单射，所以 $U=V$。把首一特征多项式按根分解，得到 $\chi_A=\chi_B\prod_e(X-\alpha_e)$。 [矩阵幂的迹等于特征根的幂和](/proof/notes?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean#l62-trace_pow_eq_sum_roots) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean&view=source&end=76#L70)

### L86 uniformClosure

在带一致收敛拓扑的函数空间中，对 $S$ 的 $K$-线性张成取拓扑闭包，再视作底层函数的子模。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean&view=source#L86)

### L90 mem_uniformClosure

用 UniformFun.hasBasis_nhds_of_basis，以对所有 $x$ 有 $\|f(x)-g(x)\|\le\varepsilon$（$\varepsilon>0$）的集合为一致邻域基。用 mem_closure_iff_nhds_basis，闭包成员条件就是每个这样的邻域都与张成相交。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean&view=source&end=92#L90)

### L96 IsApproximatingMonoid

要求子幺半群 $N$ 的底集闭合，并要求按各 $\eta>0$ 取的有限线性组合 $\sum_i c_{\eta,i}x_{\eta,i}$ 在 $\eta\to0^+$ 时一致趋于对应的第一分量 $t$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean&view=source&end=98#L96)

### L103 isApproximatingMonoid_of_mem_closure

选 $z$ 使 $f(z)\ne0$。用 mem_uniformClosure，对每个 $\eta>0$ 选有限和 $\sum_i a_{\eta,i}y_{\eta,i}$（$y_{\eta,i}\in S$），使它与 $f/f(z)$ 的一致误差至多 $\eta$。取 $N$ 为所有由题设压缩算子实现的共同特征值组的闭包。这些组本身组成子幺半群，单位由恒等算子给出，乘法由算子复合给出。即使某个 $y_{\eta,i}=0$，对应的特征关系也仍在复合下成立。

施加实现某组特征值的算子 $T$，并在 $z$ 处求值。由于 $T$ 保持给定的一致上界，第一特征值与 $\sum_i a_{\eta,i}y_{\eta,i}(z)\lambda_{\eta,i}$ 的距离至多 $\eta$。固定 $\eta$，该闭不等式依赖有限个坐标，故也在闭包上成立。取 $c_{\eta,i}=a_{\eta,i}y_{\eta,i}(z)$，便得到一致收敛与给定的成员条件。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean&view=source&end=113#L103)

### L118 IsApproximatingMonoid.tendstoUniformly_eval

按多项式的单项式与加法归纳。对单项式 $a\prod_j X_j^{m_j}$，把每个参数处的 $f_j^{m_j}$ 在 $N$ 中相乘。这个乘积仍在 $N$，其每个坐标正是相应的单项式值（不含 $a$）。用 $N$ 上的一致收敛，再用乘 $a$ 的一致连续性。加法步用有限求和的可加性与一致收敛对加法封闭。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean&view=source&end=122#L118)

### L126 newtonPoly

以 $j$ 作递归，置 $N_{0,m}=1$，并对每个 $m$ 置 $N_{j+1,m}=X_m N_{j,1}-jN_{j,m+1}$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean&view=source&end=127#L126)

### L129 eval_newtonPoly

记 $p_m$ 为幂和。先按递归对 $j$ 归纳，展开乘法并合并同类项，得到把 $p_m$ 换为 $p_m+a^m$ 时，$N_{j+1,m}$ 的新值为原值加上 $ja\,N_{j,m}(p)+a^mN_{j,1}(p)$。同一递归给出正阶的 $N_{j,m}$ 常数项为零。然后对多重集归纳。空集时正阶两边都是零，零阶两边为 $1$。加入 $a$ 后，在 $m=1$ 用上面的公式，增加量是 $(j+1)aN_{j,1}(p)$。由归纳假设即 $(j+1)!a e_j$，与初等对称函数 $e_{j+1}$ 加入 $a$ 时增加 $a e_j$ 相符。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean&view=source&end=135#L129)

### L140 exists_rep_of_pseudo

设 $k$ 代数闭且特征零，$d=\#n$。假定 $T$ 满足每个对 $d$ 维表示的迹恒成立的多项式恒等式。把 $T$ 线性延拓为 $t:k[G]\to k$。对群环上的变量，把代表元素 $\sum_g a_g g$ 的变量替换为 $\sum_g a_g X_g$，得到 $t$ 也满足相应的群环迹恒等式。特别地，对 $xy-yx$ 求值给 $t(xy)=t(yx)$。因此 $I=\{x:\forall y,\ t(xy)=0\}$ 是双边理想，取 $y=1$ 见 $t$ 在 $I$ 为零，故下推到 $Q=k[G]/I$ 上的迹形式 $\tau$。

证明 $Q$ 有限维。若可选 $d^2+1$ 个模 $I$ 线性无关的类，选代表 $x_i$，则线性形式 $y\mapsto t(x_i y)$ 线性无关。对任意同样多的 $y_j$，$\det(\operatorname{tr}(\rho(x_i y_j)))$ 在每个 $\rho:k[G]\to M_d(k)$ 上为零，因为矩阵空间仅有 $d^2$ 维。将这个行列式视为迹的多项式恒等式，可知 $\det(t(x_i y_j))=0$ 对所有 $(y_j)$ 成立。由 minors_eq_zero_iff，这些线性形式相关，矛盾。

若 $x\in Q$ 且 $x^{m+1}=\lambda^m x$ 对所有 $m\ge0$ 成立，取它的群环代表。在任意 $d$ 阶矩阵的各幂之迹上，$N_{d+1,1}$ 的值为零，因为它等于 $d+1$ 阶初等对称函数乘 $(d+1)!$。由迹恒等式得到 $N_{d+1,1}((\tau(x^i))_i)=0$。所给幂关系与递归一起说明，$N_{j+1,m+1}$ 在这些值上的值为 $\lambda^m\prod_{i=0}^j(\tau(x)-i\lambda)$。在 $m=0$ 用零积性质，得 $\tau(x)=i\lambda$ 对某个 $0\le i\le d$ 成立。

令 $\pi:G\to Q$ 为规范映射。若 $x\pi(g)x=0$ 对所有 $g$，则每个 $x\pi(g)$ 的平方为零。以上结论取 $\lambda=0$ 给 $\tau(x\pi(g))=0$，由群像的张成性和已除去的迹核得 $x=0$。用 Wedderburn 分解写 $\pi=F\circ s$，因而 $\tau\circ F$ 是有限矩阵代数直积上的循环形式。每个对角矩阵单位的像是幂等元，取 $\lambda=1$ 知迹值来自自然数。恒等式 $X_1-d=0$ 给单位元的迹为 $d$。从该循环形式构造 $d$ 维迹非退化表示，其迹在 $g$ 处等于 $\tau(\pi(g))=T(g)$。 [从循环迹形式构造表示](/proof/notes?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean#l55-exists_rep_of_trace) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean&view=source&end=170#L140)

### L175 exists_trace_limit

固定 $g$。对任一 $\eta>0$，沿 $F(g)$ 的加权有限和收敛，因为其各坐标收敛。$N$ 上的一致估计使第一坐标可由这些和一致逼近。因此在 $F(g)$ 与自身的乘积滤子上，第一坐标的差趋于 $0$。滤子非平凡，故第一坐标为 Cauchy，且最终落在完备集 $L$，得极限 $T(g)\in L$。与各坐标的迹极限合起来，由 $N$ 闭知 $p_g=(T(g),(\operatorname{tr}r_i(g))_i)$ 属于 $N$。

在所有 $p_g$ 上，统一逼近表明 $T$ 是连续函数的有限加权和的一致极限，故连续。若迹变量的多项式 $D$ 在所有同维表示的迹上为零，则每个已有表示坐标代入 $D$ 都为零。多项式求值的一致收敛使这些零值的加权和趋于 $D(T)$，故 $D(T)=0$。由伪特征标构造定理得到迹为 $T$ 的迹非退化表示 $R$。再用迹的连续性引理得到 $R$ 连续，而 $p_g\in N$ 给所需成员条件。 [从伪特征标构造表示](/proof/notes?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean#l140-exists_rep_of_pseudo) · [迹连续推出表示连续](/proof/notes?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FSemisimpleReps.lean#l159-istracenondegcontinuous_of_trace) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean&view=source&end=187#L175)

### L189 det_one_sub_smul_eq_prod_roots

在 det_aeval_neg_eq_prod_roots 中取 $q(X)=1+cX$。其在 $-N$ 处的矩阵值为 $1-cN$，在 $-\lambda$ 处的标量值为 $1-c\lambda$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean&view=source&end=191#L189)

### L193 finsum_image_eq_zero_of_fibers

按 $\psi$ 的纤维对有限集 $S$ 求和。对 $c\in\psi(S)$，在 $S$ 内的纤维非空且有限。由假设，其中每项的贡献 $G(t)/D$ 等于 $F(c)/\#\psi^{-1}(c)$，所以整个纤维总贡献为 $F(c)$。像集上的和遂等于 $(\sum_{t\in S}G(t))/D=0$。这里沿用 Lean 中除以零为零的约定，故 $D=0$ 时同一计算仍成立。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FPseudocharacter%2FFibreSum.lean&view=source&end=198#L193)
