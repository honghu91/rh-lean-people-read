# Selmer 余循环的计数与辅助素处关系

### L22 selmerZ1.card_mul_pow_le

记 $Y=\operatorname{selmerZ1}(M,S,A,L,\operatorname{range}s.v)$，$T$ 为 $N$ 上方的有限处集合，$J_v=L_v\cap Z^1(\operatorname{Dec}(A_v),M)$。假设 $S\subseteq T$。为每个 $v\in T\setminus S$ 在 $A_v$ 选 Frobenius $\phi_v$。设 $d(a)(g)=\rho(g)a-a$，定义加法映射
$$
F:Y\times\operatorname{Map}(T\sqcup\operatorname{Inf}(K),M)
\longrightarrow \left(\prod_{v\in S}J_v\right)\times\operatorname{Map}(T\setminus S,M).
$$
对 $(y,a)$，在 $v\in S$ 记录 $y-d(a_v)$ 限制于 $\operatorname{Dec}(A_v)$ 的整个函数，在 $v\in T\setminus S$ 只记录 $(y-d(a_v))(\phi_v)$。第一类数据落入 $J_v$，因为 $y$ 满足 $L_v$ 条件，且 $L_v$ 包含局部余边界。

若 $(y,a)\in\ker F$，则在 $v\in S$ 的分解群上直接有 $y=d(a_v)$。在 $T\setminus S$，$v$ 也不在分裂族中，因为分裂族在 $N$ 外。因此 $y$ 在惯性上为零，且惯性平凡作用于 $M$，使 $d(a_v)$ 也为零。差 $y-d(a_v)$ 又在 $\phi_v$ 处为零，由 `Z1.eq_zero_on_decompGroup`，差在整个分解群上为零。对无限处，选定的上方处的稳定群元素由 `eq_one_or_isComplexConj` 分为单位元与复共轭。单位元上的余循环值和余边界都为零。复共轭处也一样，由 $y$ 的 Selmer 条件和 $M$ 上作用平凡的假设。

此外 $y$ 在 $I$ 上为零，因为 $I$ 中的惯性都在 $N$ 外并避开分裂族，因而也避开 $S$。用 `PlaceAboveS.bijective_orbits` 选择轨道代表，再用 `trivialisedCocycles.exists_mem_of_orbit_reps` 把各 $a_v$ 和无限处的 $a_w$ 延拓为 $y$ 的平凡化。这样把 $\ker F$ 单射送入平凡化余循环群，因为可从第二分量读回 $y$，从代表处的函数值读回全部 $a$。由题设，$|\ker F|\le |M|^k$。局部有限性 `finite_Z1_local` 给各 $J_v$ 有限，故 $F$ 的像有限，阶至多是靶群的阶。因此
$$
|Y|\,|M|^{|T|+|\operatorname{Inf}(K)|}
\le |M|^k\,\prod_{v\in S}|J_v|\,|M|^{|T\setminus S|}.
$$
由 $S\subseteq T$ 和 $|M|>0$，消去 $|M|^{|T\setminus S|}$ 就得到所求不等式。 [Lean 源码](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSelmerRelations.lean&view=source&end=48#L22)

### L56 selmerZ1.exists_split_primes_relations

以下以 $Y(P)$ 表示允许在额外有限处集合 $P$ 分歧的 Selmer 余循环群。这个群随 $P$ 单调增大，因为仅在 $S\cup P$ 外要求惯性上的值为零。记 $G=\operatorname{Gal}(\Omega/K)$，$\chi_m$ 为模 $m$ 圆分特征。假设 $U$ 固定 $M$ 和 $\mu_m$，且不含复共轭。沿用上一引理关于 $M$ 在 $S$ 外无分歧、复共轭作用平凡以及 $L_v$ 包含局部余边界的假设。

**选择级别和分裂素处。** 取足够大的 $r$，令 $q=r!$。使 $r\ge m$ 便有 $m\mid q$。任一处都包含其素理想的绝对范数，故任给有限个处，增大 $r$ 就能使这些处全包含 $q$。先这样覆盖 $S$ 和 $\Omega^U/K$ 中分歧的有限处。由于 $\Omega^U/K$ 是有限 Galois 扩张，中间域有限。对每个中间域 $F$，用 `exists_sup_idelesUnitOff_eq_top` 选出有限个处，使主伊代尔与在这些处之外为单位的伊代尔生成全部有限伊代尔。再增大 $r$ 使这些处全部包含 $q$。于是所有这些数域都满足分裂族所需的伊代尔生成条件，同时 $K$ 在 $q$ 外各处的惯性都包含在 $U$。

满足 $x^m\in\operatorname{fixedSUnits}(q,U)$ 的 $x\in\Omega^\times$ 组成有限生成群。其 $m$ 次幂映射的核是有限循环群 $\mu_m$，像是有限生成的 $q$ 单位群的子群，后者使用 `dirichlet_fixedSUnits`。取开正规子群 $O$ 固定这些根的一组有限生成元，从而固定全体这样的根。令 $\iota=G/O$，$\pi:G\to\iota$ 为局部常值的商映射。若 $\pi(g)=\pi(h)$，则 $g$ 与 $h$ 对所有这些根作用相同。

对每个 $i\in\iota$，若该陪集与 $U$ 相交，取其中的 $u_i\in U$，否则任取 $u_i\in U$。Chebotarev 对非空开集 $U\cap\pi^{-1}(\pi(u_i))$ 给出 Frobenius 落在其中的处，并可排除任一有限集。故可逐一取互异的 $v_i$，全在 $q$ 外，附上方处 $A_i$ 和 $\phi_i\in U$。令 $I$ 是 $q$ 外、未选的处的惯性并，以上条件给分裂族 $s$。选定温和惯性生成元 $\gamma_i$。对 $g\in U$，构造保证 $\pi(\phi_{\pi(g)})=\pi(g)$。特别地，若 $\Omega^U$ 中一个 $q$ 单位的 $m$ 次根被每个 $\phi_i$ 固定，则它被每个 $g\in U$ 固定，得到 Frobenius 的检测性质。取排除集合 $T$ 为 $S$、$q$ 上方处及所有 $v_i$ 的并。

**关系数的下界。** 此处另设 $M$ 有限且平凡化余循环数满足题中的上界。记 $Y_1=Y(\operatorname{range}s.v)$，$Y_0=Y(\varnothing)$，令 $E:Y_1\to M^\iota$ 取各 $x(\gamma_i)$。$Y_0$ 包含在 $\ker E$ 中，因为 $\gamma_i$ 属于 $S$ 外 $v_i$ 的惯性。用 `finite_unramified_cocycles`，$Y_1$ 有限。所求的 $\mathbb Q/\mathbb Z$ 值关系族是 $\operatorname{im}E$ 在 $(M^\iota)^\vee$ 中的湮灭子 $A_0$。由 `card_pairingAnnihilator_mul_card`，$|A_0|\,|\operatorname{im}E|=|M|^{|\iota|}$，因此 $|Y_0||M|^{|\iota|}\le |Y_1||A_0|$。再用 L22 对 $Y_1$ 的估计，并消去正因子 $|M|^{|\iota|}$，得到题中的下界。 [湮灭子计数](/proof/notes?file=src%2FLib%2FClassField%2FGaloisCohomology%2FCupProduct.lean#l43-card_pairingannihilator_mul_card)

**生成三项关系。** 这一段也适用于把原分裂族与新的分裂处合在一起后的族。设族中三个指标 $i,j,k$ 及 $g\in G$ 满足
$$
\pi(\phi_i)=\pi(\phi_j\,g\phi_k g^{-1}).
$$
对 $q$ 单位 $y$ 取 $x^m=y$，并把单位群写成加法来比较两个作用在 $x$ 上的差。上式保证 $\phi_i x=\phi_jg\phi_k g^{-1}x$。展开 $\phi_i x-x$ 得 $(\phi_jx-x)+\phi_jg(\phi_k(g^{-1}x)-g^{-1}x)$。由于 $\phi_j\in U$ 固定 $\mu_m$，借幂剩余符号的定义和原始单位根参数化的单射性，得到
$$
b(y)_i-b(y)_j-\chi_m(g)b(g^{-1}y)_k=0.
$$
所以在分裂族指标与 $G/U$ 的乘积上，取三个坐标 $(i,1),(j,1),(k,g^{-1}U)$ 的系数 $1,-1,-\chi_m(g)$，得到符号关系，重合坐标的系数相加。$U$ 无复共轭保证 $\Omega^U$ 全虚，否则其实处会给 $U$ 中的复共轭。用 `power_residue_reciprocity` 的逆向部分，对任意 $a\in M$ 得到一个带平凡化的余循环 $c$，其在 $\gamma_i,\gamma_j,\gamma_k$ 的三个贡献分别为 $a,-a,-\chi_m(g)\rho(g^{-1})a$，其余为零。 [幂剩余互反律](/proof/notes?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSplitPrimeReciprocity.lean#l47-splitplacespower_residue_reciprocity)

这个 $c$ 属于允许在该分裂族处额外分歧的 Selmer 群。它是连续余循环，且在 $q$ 外未选处的惯性上由 $I$ 条件判零。在 $q$ 上方但不在 $S$ 的处，惯性稳定该处，故 $c$ 的值等于相应平凡化值的余边界，而惯性平凡作用于 $M$，使值为零。在 $S$ 的选定分解群上同样是余边界，因此属于 $L_v$。复共轭稳定一个无限处且平凡作用于 $M$，故其余循环值也为零。

**关系的延拓。** 任取满足原 Selmer 关系的 $\nu_i:M\to N$。对原族的上述三项余循环应用关系，得到
$$
\nu_i(a)=\nu_j(a)+\nu_k\bigl(\chi_m(g)\rho(g^{-1})a\bigr).
$$
取 $i=j=k=1$、$g=1$，由 $\pi(\phi_1)=1$ 得 $\nu_1=0$。随后取 $j=\pi(\phi_i)$、$k=1$、$g=1$，得 $\nu_{\pi(\phi_i)}=\nu_i$。若 $a,b\in U$，取 $i=\pi(a g b g^{-1})$、$j=\pi(a)$、$k=\pi(b)$，上述陪集等式成立，给出题中的加法和扭曲共轭公式。

最后给定 $T$ 外的新分裂处 $v_j$，Frobenius $\phi'_j$ 和温和惯性生成元 $\delta_j$，以及 $x\in Y(\operatorname{range}v)$。原族与新族互异且都在 $q$ 外，故合为一个分裂族。对每个新指标 $j$ 在合并族使用三项构造，三个指标取新 $j$、原 $\pi(\phi'_j)$、原 $1$，并取 $g=1$、$a=x(\delta_j)$，得到 $c_j$。$c_j$ 在新处的贡献只在 $\delta_j$，其值为 $x(\delta_j)$。在原处的贡献是分别在 $\pi(\phi'_j)$ 与 $1$ 的两个 $-x(\delta_j)$，若指标重合就相加。于是 $x-\sum_j c_j$ 在所有 $\delta_j$ 上为零。由温和生成元的判零引理，它在新处上方的整个惯性上为零，因此属于原来的 $Y_1$。又因 $x$ 在原 $\gamma_i$ 上为零，将原关系应用到此差，只留下 $\sum_j\nu_{\pi(\phi'_j)}(x(\delta_j))=0$，其中原指标 $1$ 的贡献因 $\nu_1=0$ 消失。这就是所有新分裂族所需的关系。 [在温和生成元上判定惯性值为零](/proof/notes?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSplitPrimeReciprocity.lean#l33-splitplacesapply_inertia_eq_zero) · [Lean 源码](/?file=src%2FLib%2FClassField%2FGreenbergWiles%2FSelmerRelations.lean&view=source&end=141#L56)
