# 固有基变换下的剩余域检测与域扩张

### L17 HV.map_eq_zero_of_factors

若 $v'=v\circ w$，由上同调的反变复合法则，$v'^*x=w^*(v^*x)$。当 $v^*x=0$ 时，$w^*$ 的加法性给右边为零。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FFieldExtension.lean&view=source&end=18#L17)

### L25 IsProperOver.injective_map_residue

设 $W$ 固有，系数素数 $\ell$ 在底环 $R$ 中可逆。取绝对整闭赋值环 $A$ 为 $R$ 代数。令 $Z$ 为 $W_A$ 中杀掉 $A$ 的极大理想的点所成子函子。固有性和 $\ell$ 的可逆性沿 $R\to A$ 保持，故可对 $Z\hookrightarrow W_A$ 应用 `IsProperOver.proper_base_change`，得上同调限制单射。任一 $Z$ 点的环映射杀掉极大理想，所以唯一经剩余域分解。这给 $Z\to W_{\kappa(A)}$，自然性可取余类代表检验，复合回 $W_A$ 即为包含。若类限制到 $W_{\kappa(A)}$ 为零，则限制到 $Z$ 也为零。由上述单射，类为零。 [固有基变换定理](/proof/notes?file=src%2FLib%2FCohomology%2FProperBaseChange%2FProperBaseChange.lean#l23-isproperoverproper_base_change) · [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FFieldExtension.lean&view=source&end=29#L25)

### L36 IsProperOver.isCohomEquiv_field_extension

将 $S\to T$ 看成代数闭域扩张。对每个有限子集 $t\subset T$，设 $A_t=S[t]$。由零点定理的 `nullstellensatz_exists_le_ker`，取 $S$ 代数同态 $\beta_t:A_t\to S$，它给投影 $W_{A_t}\to W_S$ 的一个截面。由固有函子的连续性及 `IsCohomContinuous.isFilteredColimit_adjoin`，$W_T$ 的每个上同调类来自某个有限阶段 $W_{A_t}$，在 $W_T$ 消没的阶段类在某个后续阶段已经消没。 [有限生成子代数的上同调连续性](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FContinuityAtlas.lean#l77-iscohomcontinuousisfilteredcolimit_adjoin)

若 $W_S$ 上的类限制到 $W_T$ 为零，由上一段从空有限集开始，得到它限制到某个 $W_{A_t}$ 为零，再沿截面拉回得原类为零，这证明单射。反之，取 $W_{A_t}$ 上的 $x$ 表示一个 $W_T$ 上的类。由 `image_subset_nonunits_valuationSubring`，取 $T$ 的赋值子环 $V\supset A_t$，使 $\ker\beta_t$ 在 $V$ 中落入极大理想。对 $v\in A_t$，$v-\beta_t(v)$ 在 $\ker\beta_t$ 中，故 $A_t\to V$ 与 $A_t\xrightarrow{\beta_t} S\to V$ 在剩余域中相同。由 L25，两条映射把 $x$ 拉回到 $W_V$ 得到同一类。再限制到 $W_T$，说明从 $x$ 得到的类也来自 $W_S$，具体是 $\beta_t$ 所给截面上的拉回。这证明满射。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FFieldExtension.lean&view=source&end=55#L36)

### L60 IsProperOver.isOpen_zero_set_and_eq_zero

记 $U_I$ 为所有 $I$ 中元素在相应测试点成为单位的子函子。用 $J$ 表示使 $x$ 在 $U_{\{b\}}$ 上消没的 $b\in T$。若 $b$ 整除 $d$，$d$ 成为单位时 $b$ 也成为单位，于是由 L17，该消没性质从 $b$ 传递到 $d$。特别地它对标量乘法封闭。$b=0$ 时仅零环测试可使之成为单位，而局部常值系数在这些测试上的相应上同调为零，故 $0\in J$。

若 $b,c\in J$，用测试环的整除可比性取幂等元 $e$，使 $b\mid ec$、$c\mid(1-e)b$。在 $U_{\{b+c\}}$ 中考察使 $e(b+c)$ 或 $(1-e)(b+c)$ 为单位的两部分。它们分别使 $b$ 或 $c$ 为单位，所以 $x$ 在两部分都为零。两个部分的并上同调稠密，因为在幂等分解中杀掉 $e$ 或 $1-e$ 的轨迹稠密。两部分的交上，乘积为零的两项都可逆，故交中只有零环点。由 `HV.mayer_vietoris_injective` 的零交情形，两部分限制联合单射，故 $b+c\in J$。 [Mayer–Vietoris 的联合单射性](/proof/notes?file=src%2FLib%2FCohomology%2FEtale%2FConnectedComponents.lean#l140-hvmayer_vietoris_injective)

若存在 $b\in J\setminus P$，则 $b$ 在 $\kappa(P)$ 是单位，因而 $x$ 在该纤维消没。反之，若 $x$ 在 $\kappa(P)$ 消没，将 $T$ 在 $P$ 局部化。这个测试的局部环是绝对整闭赋值环，剩余域就是 $\kappa(P)$，所以由 L25，$x$ 在局部化后的基变换上为零。使 $T\setminus P$ 中所有元素成为单位的点经该基变换分解，因此 $x$ 在 $U_{T\setminus P}$ 为零。该子函子是有限子集 $I\subset T\setminus P$ 所给 $U_I$ 的交，各 $U_I$ 由相对仿射的局部化给出。由固有性的连续性及 `IsCohomContinuous.isFilteredColimit_antitoneFamily`，消没已在某个有限的 $I$ 上成立。取 $b=\prod_{d\in I}d$，它不属于 $P$，且每个 $d\in I$ 整除 $b$，故 $b\in J$。

所以消没的素点集恰为 $V(J)$ 的补集，因而开。如果它是整个谱，则 $V(J)$ 为空，故 $J=T$。此时 $1\in J$，而 $U_{\{1\}}$ 是整个 $W_T$，所以 $x=0$。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FProperBaseChange%2FFieldExtension.lean&view=source&end=94#L60)
