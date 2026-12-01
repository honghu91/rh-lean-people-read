# 球形 Hecke 多项式的根串和正交关系

### L32 IsExponent.eq_zero_of_eq_zero_on_spherical

设 $(\operatorname{torusChar}(\theta),\ell)$ 是指数，各 $\theta_i$ 在单位上平凡，且 $|\theta_i(\varpi)|$ 非增。假设 $\ell$ 消去球形向量。要证明 $\ell=0$。

令 $P_m$ 的分块编号为 $i\mapsto\min(i,m)$。$P_0$ 是整群，$P_N$ 是模极大理想上三角的 Iwahori。对 $k\in P_N$，其对角均为单位。用对角单位把对角归一到 $1$，得到 pro-p Iwahori 元素。指数在两者上都不变，因为 $\theta_i$ 在单位上平凡，所以 $\ell$ 对 $P_N$ 不变。只须从 $m=0$ 归纳证明 $\ell$ 消去每个 $P_m$ 固定空间，再在 $P_N$ 上平均。 [单位对角与 pro-p Iwahori 上的指数值](/proof/notes?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean#l110-isexponentapply_diaggl_unit) · [Lean 源码 · 用单位归一化取得 $P_N$ 不变性](/?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean&view=source&end=43#L32)

已知 $\ell$ 消去 $P_m$ 固定向量。设 $x$ 被 $P_m$ 中在约化后保持第 $m$ 个坐标线的子群固定。这个线稳定子包含于 $P_{m+1}$，因此涵盖 $P_{m+1}$ 固定的向量。记 $b_i=\ell(\rho(P_{(m\,i)})x)$、$a_i=(q-1)q^i b_i$，$q$ 为剩余域基数。列向量轨道计数给出一个 $P_m$ 平均，其 $\ell$ 值为 $\sum_{i\ge m}a_i$，故此和为零。它还给出被第 $m$ 行非对角项模极大理想为零的相应块子群固定的向量 $z$，满足

$$
\ell(\rho(P_{(m\,i)})z)=a_i+(1-q^{-1})\sum_{h>i}a_h\qquad(i\ge m).
$$

[首线轨道的两种计数公式](/proof/notes?file=src%2FLib%2FGaloisRep%2FBaseChange%2FParahoricColumns.lean#l125-exists_line_orbit_sums) · [Lean 源码 · 在内层消去归纳中取轨道和](/?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean&view=source&end=49#L44)

对阈值 $j$ 归纳证明，若所有 $i\ge j$ 的 $b_i$ 为零，则 $b_m=0$。$j=0$ 直接成立。已知 $i>j$ 时 $b_i=0$，反设 $b_m\ne0$。由 $\sum_{i\ge m}a_i=0$ 必有 $j>m$。令 $D$ 仅在第 $m$ 个坐标取 $\varpi^{-1}$，取

$$
x^*=\theta_j(\varpi)\rho(D)z-q^N(1-q^{-1})x.
$$

对保持原线的元素作 $D^{-1}(\cdot)D$ 共轭，第 $m$ 列的非对角项除以 $\varpi$ 后仍整，而第 $m$ 行的非对角项乘 $\varpi$ 后入极大理想，其他所需的块条件不变。因此 $x^*$ 仍被原线稳定子固定。将 $\rho(D)$ 移到置换之后的第 $i$ 坐标，用单项式平移公式取出指数因子 $q^{N-1-i}/\theta_i(\varpi)$。这样计算 $b_i^*$，当 $i>j$ 时两项均为零，当 $i=j$ 时用 $a_j=(q-1)q^j b_j$ 得两项抵消。归纳假设给 $b_m^*=0$。由轨道公式及 $\sum_{i\ge m}a_i=0$，有 $\ell(\rho(P_{(m\,m)})z)=q^{-1}a_m$。代入 $b_m^*=0$，消去非零的 $b_m$ 后得 $\theta_j(\varpi)=q\theta_m(\varpi)$。因 $j>m$ 且 $q>1$，这与绝对值非增矛盾。 [单项式平移的赋值条件和特征值](/proof/notes?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean#l117-isexponentapply_monomial_translate) · [Lean 源码 · 构造新的固定向量并用非增性排除等式](/?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean&view=source&end=62#L50)

取阈值 $j=N$，尾段为空，故每个原线稳定子群固定的向量都被消去。特别这给 $P_{m+1}$ 固定向量上的结论。从球形情形归纳到 $P_N$ 后，利用已证 $\ell$ 的 $P_N$ 不变性得到 $\ell=0$。 [Lean 源码 · 两层有限归纳及端点](/?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean&view=source&end=62#L42)

[Lean 源码](/?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean&view=source&end=62#L32)

### L65 HasRootString

给定多项式 $P,R$、复数 $q,d$ 和长度 $t$。条件是存在多项式 $W$，使

$$
P(dX)=\left(\prod_{i=0}^{t-1}(X-q^i)\right)W(X),\qquad W\mid R.
$$

当 $d\ne0$ 时，列出的 $P$ 的根为 $d,dq,\ldots,dq^{t-1}$，并保留剩余因子的整除信息。 [Lean 源码 · 用缩放后的分解及剩余整除定义根串](/?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean&view=source&end=66#L64)

### L79 chain_lemma

设 $x\ne0$ 是酉表示中的球形共同特征向量，$T_jx=t_jx$，且 $P(X)=\sum_j(-1)^jq^{\binom j2}t_jX^{N-j}$。令 $\beta=\operatorname{diag}(\varpi,1,\ldots,1)$，$I$ 为 pro-p Iwahori，$P_I$ 为归一化平均。记 $n=N-1$，在 $I$ 固定空间取

$$
U=q^nP_I\rho(\beta)P_I,\qquad U'=q^nP_I\rho(\beta^{-1})P_I .
$$

$U$ 是题设未归一化的 $I\beta I$ Hecke 算子。由酉性和平均自伴性，$U'$ 是 $U$ 的伴随。对多项式 $G$，$G(U)$ 的伴随是 $\bar G(U')$，其中 $\bar G$ 逐系数取共轭。这可沿多项式的 Horner 展开证明。 [首坐标 Hecke 算子的公式](/proof/notes?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean#l64-heckecoset_mulsingle_zero_eq) · [Lean 源码 · 多项式伴随与两个压缩算子](/?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean&view=source&end=118#L83)

**把两种格计数写成递推。** 记 $s_j=T^1_jx$，则 $s_0=x$，$s_{n+1}=0$，因为格含第一基向量时余维至多 $n$。每个 $s_j$ 被 $I$ 固定。取超平面计数的 $r=0$ 及 $\psi=P_I$，得

$$
U s_j=q^j(t_{j+1}x-s_{j+1})\qquad(0\le j\le n).
$$

在逆转置表示中做同一计数。置 $D=\operatorname{diag}(1,\varpi^{-1},\ldots,\varpi^{-1})$ 并取 $\psi=P_I\rho(D^{-1})$。计数中的首行操作逆转置后成为首列操作，经 $D^{-1}$ 共轭在那些下方条目乘 $\varpi$，因而仍可由 $P_I$ 消去。由格对偶公式，逆转置表示的 $T_j^1$ 给 $\rho(D)s_{n-j}$，完整的 $T_j^0$ 给 $\rho(D\beta^{-1})t_{N-j}x$。代回计数得

$$
U' s_j=q^{-j}t_j U'x-q^{n-j}s_{j-1}\qquad(1\le j\le n).
$$

在球形与部分球形的零号对偶公式中，用 $T_0^0x=T_0^1x=x$，得到 $x=t_N\rho(D\beta^{-1})x=\rho(D)s_n$。于是 $t_N\ne0$，$U'x=q^nt_N^{-1}s_n$，且 $UU'x=q^{2n}x$。这也表明 $U,U'$ 都保持 $V=\operatorname{span}\{s_0,\ldots,s_n\}$。 [超平面计数](/proof/notes?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean#l115-partialhecke_hyperplane_count) · [格的逆转置对偶](/proof/notes?file=src%2FLib%2FLocalGL%2FIwahori%2FHeckeCounts.lean#l173-partialhecke_dual) · [Lean 源码 · 对原表示及对偶表示读出递推和端点](/?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean&view=source&end=120#L88)

**除差恒等式。** 令 $a_j=(-1)^jq^{\binom j2}t_j$，$p_m(X)=\sum_{j=0}^m a_jX^{m-j}$。由 $t_0=1$ 和 $p_{m+1}=Xp_m+a_{m+1}$，$U$ 的递推给 $v_m=p_m(U)x=(-1)^m q^{\binom m2}s_m$，直到 $m=N$。此时 $p_N=P$，所以 $P(U)x=0$，且 $V$ 是 $x$ 的 $U$ 循环空间。置 $Q=q^n/q=q^{n-1}$。$U'$ 的递推写成 $U'v_m=q^{-m}a_mU'x+Qv_{m-1}$，对 $1\le m\le N$ 成立，最后一项由 $v_N=0$ 和 $U'x=q^nt_N^{-1}s_n$ 验证。

设 $D_{c,m}(X)=(p_m(X)-p_m(c))/(X-c)$，这是多项式，且 $D_{c,m+1}=cD_{c,m}+p_m$。结合 $U'$ 在 $v_m$ 上的递推，按 $m$ 归纳得到

$$
c U'D_{c,m}(U)x
=q^{-m}p_m(qc)\,U'x+QD_{c,m}(U)x-U'v_m.
$$

这里从 $m$ 到 $m+1$ 时，$-U'v_{m+1}$ 正好消掉右侧增加的 $q^{-m-1}a_{m+1}U'x+Qv_m$。取 $m=N$，写 $u=D_{c,N}(U)x$、$a=q^{-N}P(qc)$，便得

$$
(U-c)u=-P(c)x,\qquad cU'u=aU'x+Qu.
$$

[Lean 源码 · 用 Horner 和除差递推建立两条算子恒等式](/?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean&view=source&end=137#L121)

**控制根串的上端。** 若 $P(c)=0$，则 $Uu=cu$。利用 $UU'x=q^{2n}x$，将第二条恒等式与 $U'x$ 配对，得到

$$
c(q^{2n}-Q)B(x,u)=a q^{2n}B(x,x).
$$

再和 $u$ 配对，消去 $B(u,x)$，得到

$$
(|c|^2-Q)B(u,u)=\frac{|a|^2q^{2n}}{q^{2n}-Q}B(x,x).
$$

因为 $q>1$，$q^{2n}-Q>0$。若 $P(qc)\ne0$，则 $a\ne0$，右端严格为正。由 $B(u,u)\ge0$ 得所需 $|c|^2\ge q^{N-2}$。 [Lean 源码 · 组合两个伴随配对并应用正定性](/?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean&view=source&end=142#L136)

**消去相邻根并得到正交性。** 若 $P(c)=P(qc)=0$ 且 $c\ne0$，上述等式给 $B(x,u)=0$、$U'u=(Q/c)u$。用伴随性把 $U$ 的每一幂移到 $u$ 一侧，得 $B(G(U)x,u)=0$ 对所有 $G$ 成立。取 $G=D_{c,N}$，得 $B(u,u)=0$，所以 $(P/(X-c))(U)x=0$。 [Lean 源码 · 分别使用两根和正定性消去一个线性因子](/?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean&view=source&end=148#L143)

现在 $P(d^{-1}X)=\prod_{j=0}^{k}(X-q^j)W(X)$ 且 $W\mid R$。令 $c_j=q^j/d$。以下证明 $(X-c_k)W(dX)$ 在 $U$ 上消去 $x$。若 $k=0$，这个多项式与 $P$ 成比例。若 $k>0$，先对长度 $k$ 的首段应用归纳，把最后一个因子并入余项，得到 $v=(U-c_k)W(dU)x$ 满足 $Uv=c_{k-1}v$。用两个相邻根 $c_{k-1},c_k$ 的消去结论，得 $\prod_{j<k-1}(U-c_j)v=0$。由于这些根互异，其作用在 $v$ 上的标量积非零，故 $v=0$。把 $W(dX)$ 换成它的倍数 $R(dX)$ 仍为零。 [Lean 源码 · 对根串长度归纳并利用不同根的非零差](/?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean&view=source&end=159#L149)

令 $G(X)=(dX-q^k)R(dX)$。因 $G(U)x=0$，且 $V$ 由 $U$ 循环生成，$G(U)$ 在 $V$ 上为零。另一方面 $\overline G(U')x\in V$，并由伴随性与 $V$ 正交，正定性迫使 $\overline G(U')x=0$。故对任意 $I$ 固定的 $y$，有 $B(x,G(U)y)=0$。 [Lean 源码 · 把消去结论传到伴随算子及所有测试向量](/?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean&view=source&end=152#L131)

[Lean 源码](/?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean&view=source&end=159#L79)

### L166 isRoot_string_of_norm

设 $P(c)=0$、$|c|^2q^k=q^N$。先比较球 Hecke 算子的伴随。局部对偶公式把 $T_j$ 的伴随写成 $T_{N-j}$ 再乘 $\varpi^{-1}I_N$ 的作用。由于 $T_N$ 就是 $\varpi I_N$ 的作用，$x$ 上有 $t_N\ne0$，且 $\bar t_j=t_{N-j}/t_N$。将该等式代入 $P$ 的系数，反转指标并比较 $q$ 的幂，得对 $z\ne0$，

$$
\overline{P(z)}
=\frac{(-\bar z)^N}{t_Nq^{\binom N2}}\,
P\big(q^{N-1}/\bar z\big).
$$

因此根关于 $z\mapsto q^{N-1}/\bar z$ 成对。对 $z=cq^i$，对应根是 $cq^{k-1-i}$。 [球 Hecke 算子的对偶公式](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean#l190-heckegl_dual) · [Lean 源码 · 将伴随等式代入反序的多项式系数](/?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean&view=source&end=179#L166)

对 $0\le i<k$ 作强归纳。$i=0$ 是题设。若 $i>0$ 而 $cq^i$ 非根，则前一根 $cq^{i-1}$ 的后继缺失，根串上端界给 $|c|^2q^{2(i-1)}\ge q^{N-2}$。用 $|c|^2q^k=q^N$，得到 $2i\ge k$。因此 $j=k-1-i<i$ 且 $j\ge0$。归纳给 $cq^j$ 为根，而对偶配对使 $cq^i$ 亦为根，矛盾。故整个指定根串都存在。 [根串的上端界及相邻根消去](/proof/notes?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean#l79-chain_lemma) · [Lean 源码 · 根的上端界迫使镜像索引已有归纳结论](/?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean&view=source&end=182#L180)

[Lean 源码](/?file=src%2FLib%2FLocalGL%2FTadic%2FChainLemma.lean&view=source&end=182#L166)
