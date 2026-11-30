# 绝对整闭子环的分裂与 Mayer–Vietoris

### L16 aicSubrings

`aicSubrings γ` 由 $K$ 的子环 $B$ 构成，要求 $B$ 含 $\gamma(D)$ 且绝对整闭，即其正次数首一多项式在 $B$ 中有根。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FSubringSplitting.lean&view=source#L16)

### L19 aicSubrings.extendedIdeal

因 $\gamma(D)\subseteq B$，先把 $\gamma$ 的陪域限制到 $B$，再取 $J$ 沿此环同态的像理想，得到由 $\gamma(J)$ 生成的理想 $JB$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FSubringSplitting.lean&view=source#L19)

### L23 aicSubrings.quotientFunctor

对每个 $B$ 取 $B/JB$。若 $B\subseteq C$，包含把 $JB$ 送入 $JC$，因为生成元在 $C$ 中仍来自 $\gamma(J)$。因此包含诱导商映射。恒等与复合可在商的代表元上检验。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FSubringSplitting.lean&view=source&end=24#L23)

### L26 类型类实例 L26

由 $S\subseteq T$ 得子环包含 $S\hookrightarrow T$，以它定义 $T$ 的 $S$ 代数结构。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FSubringSplitting.lean&view=source#L26)

### L28 类型类实例 L28

从 $S\subseteq T\subseteq U$ 的复合包含与 $S\subseteq U$ 的包含一致，得到 `IsScalarTower`。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FSubringSplitting.lean&view=source#L28)

### L30 类型类实例 L30

子环 $S$ 到 $K$ 的包含是单射。由 `IsAIC.mem_range_of_isIntegralElem`，$K$ 中任何整于 $S$ 的元素都已在 $S$ 中。`isIntegrallyClosedIn_iff` 因而给出所需整闭性。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FSubringSplitting.lean&view=source&end=31#L30)

### L34 IsAIC.isLocalization_away

写 $y=x^{-1}\in T$，其中 $xy=1$ 保证 $x\ne0$。将 $S[x^{-1}]$ 依其泛性质映到 $K$，形如 $s/x^n$ 的元素被送到 $sy^n$，所以像 $C$ 包含于 $T$ 且含 $S,y$。由 `IsAIC.of_isLocalization`，此局部化绝对整闭，故其满射像 $C$ 由 `IsAIC.of_surjective` 绝对整闭。假设中的极小性给出 $T\subseteq C$，因而 $C=T$。若分数映到零，乘可逆的 $x^n$ 后其分子为零，故映射单射。于是 $T$ 是 $S$ 在 $x$ 处的局部化。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FSubringSplitting.lean&view=source&end=39#L34)

### L46 aicSubrings.exists_split_mayer_vietoris

设 $K$ 代数闭，$D$ 的整除关系全可比，素数 $\ell$ 在 $D$ 可逆，且 $B$ 是含 $\gamma(D)$ 的绝对整闭子环，未达到 $K$ 的赋值子环条件。写 $A$ 为 $B$ 的底层子环，$I=JA$。反设不存在所需分裂。对 $t\in K$，记 $C_t$ 为 $A[t]$ 在 $K$ 中的整闭包。由 `integralClosure_subring_le_iff`，它是 $K$ 中含 $A,t$ 的最小整闭子环。因 $K$ 代数闭，$C_t$ 绝对整闭。

设 $t,t^{-1}$ 都在 $A$ 之外，令 $s=t^{-1}$，取 $B_1=C_t$、$B_2=C_s$、$B_3=C_t\vee C_s$。二者都严格扩大 $A$。任一含 $A$ 的赋值子环 $V\subseteq K$ 含 $t$ 或 $s$，且整闭，故含 $B_1$ 或 $B_2$。于是同时属于 $B_1,B_2$ 的元素属于所有这样的 $V$，由 `eq_iInf_of_isIntegrallyClosedIn` 属于 $A$，从而 $B_1\cap B_2=A$。由 `IsAIC.isLocalization_away` 及各 $C_t$ 的极小性，$B_3=B_1[1/t]=B_2[1/s]$，故也绝对整闭。$B_1,B_2$ 均包含于 $A[t,s]$ 在 $K$ 中的整闭包，故 $B_3$ 整于 $A[t,s]$。

两个商谱 $\operatorname{Spec}(B_i/JB_i)$ 的像覆盖 $\operatorname{Spec}(A/I)$。事实上，对后一谱的一点，将其提升为 $A$ 中的素理想 $\mathfrak p$。取支配 $A_{\mathfrak p}$ 的赋值子环 $V$，即极大理想在 $A$ 上收缩为 $\mathfrak p$。$V$ 含某个 $B_i$，而 $B_i\to V\to k(V)$ 杀掉 $JB_i$，故其核在该商谱上给出 $\mathfrak p$ 的原像。

如果 $A$ 是局部环，或者存在 $a\in A$ 满足
$$
a(1-t)=1,\qquad (a-1)(s-1)=1,\qquad B_1=A[1/a],
$$
且 $a(a-1)\in I$ 或对每个 $r\in I$ 均可解 $\varepsilon+r\varepsilon^2=1$。其理想条件来自 `exists_map_dvd_of_mem_map`，因为 $I$ 的任意扩张由 $D$ 中 $J$ 的像生成，而整除在 $D$ 中可比。$\ell$ 在 $A$ 中为单位，因为它在 $D$ 中为单位。引理给出两限制之差的满射。若两片的局部常值函数在 $B_3/JB_3$ 的谱上限制相同，则对每个 $c\in\mathbb Z/\ell$，两函数的 $c$ 纤维是相容的开闭集。引理给出 $k_c\in A$，使两个纤维分别为 $k_c$ 在两片商谱上的基本开集。两片覆盖 $\operatorname{Spec}(A/I)$，所以每点落在唯一一个 $D(k_c)$ 中，按 $c$ 取值即得局部常值粘合函数。覆盖也使两个限制联合单射。由此得到所需短正合列及分裂，与反设矛盾。 [射影线上的 Mayer–Vietoris 引理](/proof/notes?file=src%2FLib%2FCohomology%2FProperBaseChange%2FKummerLine.lean#l64-line_mayer_vietoris) · [全可比整除下的扩张理想](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FTestRings.lean#l30-exists_map_dvd_of_mem_map)

现对任意 $b\in A$，若 $b,1-b$ 都非单位，则 $b\ne0,1$，并可取
$$
t=1-b^{-1},\qquad s=1+(b-1)^{-1}.
$$
二者互逆且都在 $A$ 之外，否则 $b$ 或 $1-b$ 将有逆元。它们满足上面 $a=b$ 的两条等式。$C_t=A[1/b]$，因为 $A[1/b]$ 绝对整闭、含 $t$，而含 $t$ 也就含 $b^{-1}=1-t$。所以只要 $b(b-1)\in I$，或上述关于全体 $r\in I$ 的方程可解，便推出 $b$ 与 $1-b$ 中至少一个是单位。

对任意 $r\in I$，由绝对整闭性解 $\rho^2-\rho=r$。将刚证的结论用于 $b=\rho$，得到 $\rho$ 或 $1-\rho$ 是单位。取其中一个单位 $u$，则 $u^2-u=r$，于是 $\varepsilon=u^{-1}$ 满足 $\varepsilon+r\varepsilon^2=1$。这对每个 $r\in I$ 成立，故再对任意 $b$ 应用上述单位判据，得 $A$ 局部。原假设给出某个 $t,t^{-1}\notin A$。用已得到的局部性对该对元素应用 `line_mayer_vietoris`，得到所需分裂，与开头假设矛盾。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FSubringSplitting.lean&view=source&end=97#L46)
