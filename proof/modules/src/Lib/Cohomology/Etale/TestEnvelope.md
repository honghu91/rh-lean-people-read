# 测试环的方程闭包与函子化包络

### L15 Envelope.IsSolution

按方程编号定义解。编号 $0$ 要求 $x^2=x$、$a_0\mid xa_1$ 且 $a_1\mid(1-x)a_0$。编号 $1$ 要求每个 $j$ 上 $a_0^j\mid a_{j+1}-x$。编号 $m+2$ 要求 $\sum_{j<m}a_jx^j=0$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FTestEnvelope.lean&view=source&end=17#L15)

### L21 Envelope.SolutionName

一个形式名字由方程编号、每个系数所用的有限变量数、相应的 $B$-系数多项式以及各变量的已构造名字组成。它是归纳类型，因此可按这些子名字递归求值。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FTestEnvelope.lean&view=source&end=22#L21)

### L26 Envelope.IsSolutionClosed

要求 $g$ 单射，并且对任一编号和任一 $W$ 中的系数序列，只要把系数送入 $V$ 后方程有解，就有解属于 $g(W)$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FTestEnvelope.lean&view=source&end=27#L26)

### L34 Envelope.exists_isSolutionClosed

在每个形式名字上递归赋值。已知子名字的值，沿 $\phi$ 对其系数多项式求值，再从相应方程的解谓词中作选择。若该方程有解，所选值就是解。用这些值对全部名字变量作多项式求值，得延拓 $\phi$ 的 $g$，其核商到 $V$ 的映射单射。

若系数来自核商，对每个系数选一个多项式代表。每个多项式只依赖有限个名字变量，故可按有限变量重新表示。把这些系数多项式和所用子名字组装成该方程的一个新名字。若方程在 $V$ 可解，这个新名字对应的变量通过定义求值为一个解，因此该变量的核商类给出所需见证。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FTestEnvelope.lean&view=source&end=39#L34)

### L41 Envelope.IsSolutionClosed.map_dvd_iff

正向的证明把 $g(x)\mid g(y)$ 写成 $g(x)z-g(y)=0$ 有解。在线性方程中取系数 $(-y,x)$，编号为 $4$。解闭包给出形如 $g(w)$ 的解，单射性推出 $xw=y$。反向直接对整除关系应用 $g$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FTestEnvelope.lean&view=source&end=43#L41)

### L47 Envelope.IsSolutionClosed.isTest

若 $V$ 是零环，单射使 $W$ 也是零环，测试环的三项条件直接成立。否则，首一正次数多项式映入 $V$ 后仍首一同次数，并在该测试环中有根。记 $m$ 为包括首项在内的系数个数，写作编号 $m+2$ 的方程。解闭包给出来自 $W$ 的根，单射性把等式拉回 $W$。$V$ 中的比较条件给出编号 $0$ 的解，闭包给出来自 $W$ 的解。幂等性由单射性拉回，两条整除关系由 L41 拉回。最后约化性沿单射从 $V$ 传到 $W$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FTestEnvelope.lean&view=source&end=51#L47)

### L56 Envelope.exists_functorial_test

给定环族 $R_o$，取所有形如 $Q=R_o[\text{形式名字}]/I$ 且为测试环的候选商。对任意环 $S$，令 $E(S)$ 为对所有 $(Q,S\to Q)$ 取这些 $Q$ 的积，$\theta_S$ 是对应坐标映射的乘积。对 $f:S\to S'$，沿 $(Q,S'\to Q)\mapsto(Q,S\xrightarrow{f}S'\to Q)$ 重取坐标，得到 $E(f)$。恒等与复合逐坐标成立，也给出 $\theta$ 的自然性。由测试环的乘积性质，$E(S)$ 为测试环。 [测试环条件对乘积保持](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FTestRings.lean#l38-istestpi)

对给定的到测试环的映射 $\phi:R_o\to A$，L34 给出延拓和解闭核商。由 L47，这个核商是测试环，故它连同 $R_o$ 到核商的映射出现在 $E(R_o)$ 的一个坐标中。投影到该坐标再沿核商嵌入 $A$，所得 $\psi$ 与 $\theta_{R_o}$ 复合即为 $\phi$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FEtale%2FTestEnvelope.lean&view=source&end=62#L56)
