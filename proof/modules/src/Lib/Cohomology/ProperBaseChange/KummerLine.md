# 仿射图粘合与局部常值函数的 Mayer–Vietoris 满射

### L20 eventually_mem_span_closure

把 $z$ 写成以 $f(i)$ 为生成元、系数在 $A$ 中的有限和。只需 $T$ 包含该表示的支撑，且 $S$ 包含支撑上使用的系数。此时原表示就是在 $S$ 生成的子环上、用 $f(T)$ 作生成元的线性组合，给出了 atTop 所要求的有限阈值。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FKummerLine.lean&view=source&end=24#L20)

### L26 eventually_zpow_mul_mem_range

由 $D=B[1/t]$，存在 $a\in B$ 和 $n\ge0$，使 $\tau^n x$ 等于 $a$ 的像。对任意整数 $j\ge n$，写 $j=n+m$，其中 $m\ge0$。此时 $\tau^j x$ 是 $a t^m$ 的像。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FKummerLine.lean&view=source&end=28#L26)

### L35 exists_noetherian_fg_filtration

设 $\tau=t=s^{-1}$，$L_0=A[\tau,\tau^{-1}]$。由整性，取包含 $G$ 的有限生成 $L_0$-代数，其作为 $L_0$-模有有限生成集 $S$。用 $S$ 展开 $G\cup\{1\}$ 与 $S S$ 中的元素。所用系数是有限个 Laurent 和。由 L20 与 L26，可同时选整数 $k\ge0$ 及由有限集合生成的子环 $R\subset A$，使这些系数均在 $\tau^{-k},\ldots,\tau^k$ 的 $R$-张成中，且对 $x\in S$，$\tau^j x$ 在 $j\ge k$ 时来自 $B$，$\tau^{-j}x$ 在 $j\ge k$ 时来自 $C$。

记 $M(a,b)$ 为 $\tau^i x$（$a\le i\le b$，$x\in S$）的 $R$-张成。于是 $Y=M(-k,k)$ 包含 $G\cup\{1\}$，也包含 $S S$。$R$ 是 Noether 环，因为它是有限生成的整数代数，故有限生成的 $Y$ 为 Noether 模。合并指数并用 $S S\subseteq Y$，得 $M(a,b)M(c,d)\subseteq M(a+c-k,b+d+k)$。由 $1\in Y$ 及该乘积式归纳，每个 $Y^n$ 包含于某个 $M(i,j)$。取 $P=M(k,j)$、$Q=M(i,-k)$。按指数阈值，两者分别落在 $B,C$ 的像中，且乘积式给出 $PQ\subseteq M(i,j)$。把 $[i,j]$ 中的指数按 $\le-k$、$[-k,k]$、$\ge k$ 覆盖，得到 $M(i,j)\subseteq P+Q+Y$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FKummerLine.lean&view=source&end=62#L35)

### L64 line_mayer_vietoris

先处理开闭集。由 PrimeSpectrum.isClopen_iff，把它们写成两个幂等元的基本开集，并提升幂等元为 $x\in B$、$y\in C$。两像在 $D/K$ 中仍幂等，且定义同一基本开集，故由 basicOpen_injOn_isIdempotentElem 两像相等。因此 $x(1-y)$、$y(1-x)$ 均落在 $ID$。把 $h_I$ 用于 $D\times D$，得一个 $\varpi\in I$ 及 $\alpha,\beta\in D$，使这两个元素分别为 $\varpi\alpha,\varpi\beta$。

对 $\{x,y,\alpha,\beta\}$ 用 L35 取得 Noether 模 $F$。设 $\phi:B\times C\to D$ 为两像之差，$E$ 为 $F$ 生成的子代数。L35 对每个 $F^j$ 的包含式给出 $E\subseteq\operatorname{im}\phi+F$。在 $F$ 中，子模 $\{z:\varpi^k z\in\operatorname{im}\phi\}$ 是递增链，取相邻相等的两项 $k,n=k+1$。令 $P(Z)=1-(1-Z^n)^n$。$P(x)(1-P(y))$ 在 $E$ 中被 $x^n(1-y)^n$ 整除，交换 $x,y$ 后同理。故 $P(x)-P(y)=\varpi^n(\phi(w)+z)$，其中 $w\in B\times C$、$z\in F$。减去 $\varpi^n w$ 后知 $\varpi^n z\in\operatorname{im}\phi$，由相邻相等得 $\varpi^k z=\phi(v)$。于是再减去 $\varpi v$ 后两值在 $D$ 中一致。由 $h_A$ 该对值来自 $A$ 的同一个元素。修正项在两商环中为零，$P$ 在幂等元上为恒等，故所得元素给出原开闭集。

再证局部常值函数的满射。先证明任一 $D/K$ 中的 $\ell$ 次单位根都可提升为 $W\in D$，使 $W^\ell=a_Ba_C$，其中 $a_B\equiv1\bmod J$、$a_C\equiv1\bmod L$。若 $I$ 中某元素在 $D$ 中可逆，则 $D/K$ 是零环，三者均取 $1$。否则对任一初始提升 $w$，由 $h_I$ 写 $w^\ell=1+\varpi G$，其中 $\varpi\in I$。

在局部化图的情形，记假设中的基环元素为 $a$。$a-1$ 与 $t$ 在 $B=A[1/a]$ 中相差一个单位，故 $D=A[1/(a(a-1))]$。取 $m,j$ 使 $G=j/(a^m(a-1)^m)$，再取 $u,v$ 使 $u a^m+v(a-1)^m=1$。$a(a-1)$ 在 $D$ 可逆，故按当前假设它不属于 $I$，可以解 $\epsilon+(\varpi j uv)\epsilon^2=1$。设 $U=(1-t)^m$、$V=(s-1)^m$。在 $D$ 中有 $vU+uV=UV$、$jUV=G$，所以
$$
(1+\varpi\epsilon jvU)(1+\varpi\epsilon juV)=1+\varpi G.
$$
两个因子分别在 $B,C$ 中，在相应商环均等于 $1$，可取 $W=w$。

若 $A$ 为题设局部环，则 $\varpi$ 属于其极大理想，因为 $\varpi$ 若在 $A$ 中可逆，其像在 $D$ 中也可逆。用 L35 取包含 $1,G$ 的模 $N$，再取包含 $N^{\ell+1}$ 和 $PQ$ 的有限生成模，生成元写作 $a_i+b_i+y_i$，其中三项分别在 $P,Q,N$ 中。选择 $a_i,b_i$ 在 $B,C$ 中的提升。记 $L_a,L_b,L_y$ 为用变量 $X_i$ 对相应三组元素取的线性和，且令 $c=-(G+L_y)/\ell$。二项展开给出
$$
(1+\varpi c)^\ell(1+\varpi G)=1+\varpi(G+\ell c+\varpi\Phi),
$$
其中 $\Phi$ 落在 $N^{\ell+1}$ 的多项式系数张成中。$L_aL_b$ 落在 $PQ$ 的张成中，故可写 $\Phi-L_aL_b=\sum_i p_i(X)(a_i+b_i+y_i)$，$p_i$ 的系数在 $A$ 中。多变量 Hensel 引理给出系统 $X_i=\varpi p_i(X)$ 的解 $x$，因为右侧的系数都在极大理想。代入得 $\varpi(\Phi-L_aL_b)(x)=(L_a+L_b+L_y)(x)$，所以 $(w(1+\varpi c(x)))^\ell=(1+\varpi L_a(x))(1+\varpi L_b(x))$。两个因子在相应商环中仍为 $1$，而修正的 $W=w(1+\varpi c(x))$ 与 $w$ 在 $D/K$ 中同余。 [多变量 Hensel 引理](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FMultivariateHensel.lean#l11-isaiclocalmultivariate_hensel)

最后取 $\ell$ 次分圆多项式在 $A$ 中的根 $\zeta$。由于 $\ell$ 可逆，其在各处整环像中的阶为 $\ell$。对给定局部常值 $v$，由 exists_ringHom_of_locallyConstant 实现逐点的 $\zeta^{v}$ 为 $D/K$ 中的单位根。取上述分解，再在 $B,C$ 中分别取 $a_B,a_C$ 的 $\ell$ 次根 $x_0,y_0$。若 $x_0y_0=0$，由 $D$ 为整环得 $W=0$；否则在分式域中除以 $x_0y_0$ 后所得单位根是 $\zeta$ 的幂。两种情形都可写 $W=\zeta^i x_0y_0$。在两商环的每个素理想处，$x_0,y_0$ 模该素理想是唯一的 $\zeta$ 的指数 $0\le j<\ell$。这些指数是局部常值的，因为排除任意一组指数的集合等于对应主开集 $D(x_0-\zeta^j)$ 或 $D(y_0-\zeta^j)$ 的有限交。分别记指数函数为 $e_B,e_C$。在交叠谱的每个剩余域中读出 $W$ 的指数，在 $\mathbb Z/\ell$ 中得到 $v=i+e_B+e_C$，后两项沿两张图拉回。故 $i+e_B$ 与 $-e_C$ 之差给出所需原像。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FKummerLine.lean&view=source&end=161#L64)
