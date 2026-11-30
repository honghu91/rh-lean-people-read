# 一次素理想的 Frobenius 与滤子

### L22 chebotarev

设 $W$ 是绝对 Galois 群的非空开集，$S$ 是有限处的有限集。取 $g\in W$，利用 profinite 拓扑选开正规子群 $U$ 使 $gU\subseteq W$。记 $H=\langle g\rangle U$、$L=\Omega^H$。由第二同构定理，有限群 $H/U$ 是 $\langle g\rangle$ 的循环商，故存在连续特征 $\chi:H\to\mathbb Q/\mathbb Z$，核为 $U$。由 Artin 映射满射，取有限伊代尔 $a$，使 $\operatorname{Art}_L(a)$ 是 $g$ 在 $H$ 阿贝尔化中的像。

有限伊代尔上的 $\chi\circ\operatorname{Art}_L$ 有开核，包含全正主伊代尔和来自 $\Omega^U/L$ 的范数。对其应用 `second_inequality`，以 $a^{-1}$ 为指定的陪集代表，可得无穷多个范数为素数的 $L$ 处 $w$，使均匀元伊代尔 $\varpi_w a$ 落入这个核。有限扩张下只有有限多个 $w$ 位于给定有限集 $S$ 上方，而在除有限多处以外，$\Omega^U/K$ 的惯性群都落在 $U$。故可同时选 $w$ 使底处 $v$ 不在 $S$，且 $v$ 上各惯性群包含于 $U$。

因为 $w$ 的剩余域大小是 $v$ 的剩余域大小的 $f(w/v)$ 次幂且为素数，故 $f(w/v)=1$，两处剩余域大小相等。取 $A$ 在 $w$ 上，与 $\varpi_w$ 的局部 Artin 像对应的算术 Frobenius 为 $\sigma$，这里 Artin 像是 $\sigma^{-1}$ 的阿贝尔化像。由 $\varpi_w a$ 在核得 $\chi(\sigma)=\chi(g)$，所以 $\sigma\in gU\subseteq W$。剩余域大小相等使 $\sigma$ 也是 $v$ 在 $A$ 的算术 Frobenius。该处任意另一个算术 Frobenius $\tau$ 与 $\sigma$ 相差一个惯性元素，从而同样落在 $gU$。 [第二不等式给出的素处](/proof/notes?file=src%2FLib%2FClassField%2FGlobal%2FAlbertBrauerHasseNoether.lean#l64-second_inequality) [Lean 源码](/?file=src%2FLib%2FClassField%2FChebotarev%2FFrobeniusFilter.lean&view=source&end=41#L22)

### L45 FrobeniusDatum

一个数据项包括数域 $E$ 上范数为素数的有限处 $w$、在其上方的赋值环 $A$，以及一个元素 $s\in G_E$。要求 $s^{-1}$ 在 $A$ 的剩余域上作用为 $w$ 的剩余域大小次幂，即 $s$ 为几何 Frobenius。 [Lean 源码](/?file=src%2FLib%2FClassField%2FChebotarev%2FFrobeniusFilter.lean&view=source&end=47#L45)

### L51 mostFrobenii

定义一个子集 $X$ 为大集，若每个非空开集 $V\subseteq G_E$ 都有非空开子集 $O$，使除有限多个处外，所有处于 $O$ 的几何 Frobenius 数据都属于 $X$。全集满足条件。若 $X$ 满足条件，任何包含它的集合沿用同样的 $O$ 和有限例外。若 $X,Y$ 都满足条件，先为 $X$ 在 $V$ 内选 $O_X$，再对 $Y$ 缩小 $O_X$ 至 $O_Y$。在 $O_Y$ 中同时排除两组有限例外，即得到 $X\cap Y$ 的条件。因此这些大集构成一个滤子。 [Lean 源码](/?file=src%2FLib%2FClassField%2FChebotarev%2FFrobeniusFilter.lean&view=source&end=54#L51)

### L58 mostFrobeniiAt

通过投影 $(w,A,s)\mapsto s$ 将 $g$ 的邻域滤子拉回到 Frobenius 数据，再与 L51 的滤子取下确界。于是同时施加“几乎所有处的 Frobenius”与“Frobenius 趋向 $g$”两项条件。 [Lean 源码](/?file=src%2FLib%2FClassField%2FChebotarev%2FFrobeniusFilter.lean&view=source&end=59#L58)

### L63 tendsto_mostFrobeniiAt

由 L58，此滤子包含 Frobenius 投影拉回的每个 $g$ 的邻域，故该投影沿此滤子趋于 $g$。用 $f$ 在 $g$ 的连续性复合，得到 $f(s)$ 趋于 $f(g)$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FChebotarev%2FFrobeniusFilter.lean&view=source&end=65#L63)

### L67 eventually_mostFrobenii

选出有限例外处集，使其余处均满足 $p$。对任意非空开集 $V$，取 $O=V$。该有限集之外，在 $O$ 的每个 Frobenius 数据满足 $p(w)$，由 $H$ 推出 $q$。这正是 L51 的大集条件。 [Lean 源码](/?file=src%2FLib%2FClassField%2FChebotarev%2FFrobeniusFilter.lean&view=source&end=68#L67)

### L72 mostFrobenii_push

取目标 Galois 群的非空开集 $V$。若 $\phi^{-1}(V)$ 为空，则 $V$ 内的数据不可能来自 $E$，可直接取 $V$。否则在 $\phi^{-1}(V)$ 用 $X$ 的大集条件取非空开子集 $O$ 及有限例外处集 $S$。由 $\phi$ 为开嵌入，$\phi(O)$ 是 $V$ 的非空开子集。排除有限的 $\pi(S)$ 后，任何满足题设的原数据的处都在 $S$ 外，且因 $\phi$ 单射，其 Frobenius 元素必在 $O$，故属于 $X$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FChebotarev%2FFrobeniusFilter.lean&view=source&end=76#L72)

### L78 dense_of_mostFrobenii

在任意非空开集 $V$ 中，由大集假设取非空开子集 $O$，使 $O$ 内范数为素数的几何 Frobenius 在有限例外处外都满足 $p$。对 $O^{-1}$ 和该有限例外集应用 L22，找算术 Frobenius $\sigma\in O^{-1}$，其逆为 $O$ 中的几何 Frobenius，所以 $p(\sigma^{-1})$ 成立。因而每个非空开集都与 $\{g:p(g)\}$ 相交，给出稠密性。 [Lean 源码](/?file=src%2FLib%2FClassField%2FChebotarev%2FFrobeniusFilter.lean&view=source&end=80#L78)

### L82 类型类实例 L82

将 L58 中关于邻域的拉回条件沿 Frobenius 投影改写为像滤子的条件。像滤子的每个大集都稠密，这是 L78 应用于该集合的成员谓词。每个稠密集与 $g$ 的任意邻域相交，所以像滤子与邻域滤子的下确界非底。由滤子推送与拉回的非底判据，`mostFrobeniiAt` 非底。 [Lean 源码](/?file=src%2FLib%2FClassField%2FChebotarev%2FFrobeniusFilter.lean&view=source&end=83#L82)
