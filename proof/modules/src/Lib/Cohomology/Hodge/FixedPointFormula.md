# 对角类的拉回与点类

### L25 scaledGraph

在平方零扩张 $A\oplus M$ 上，以 $(a,m)\mapsto(a,tm)$ 给第一分量预复合，再应用 $u$。第二分量直接应用 $c$。两个自然变换经积的泛性质组成 scaledGraph。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FFixedPointFormula.lean&view=source&end=26#L25)

### L30 constMap

在 $A$ 上把所有输入送至 $X(k\to A)(z)$。对 $A\to B$，$k\to A\to B$ 等于 $k\to B$，故各分量由 $X$ 的函子性相容。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FFixedPointFormula.lean&view=source&end=32#L30)

### L40 exists_diagonal_local_terms

设 $X$ 有维数 $d$ 的图册，取带对角支撑的类 $\widetilde\delta$，令 $\delta$ 为忘掉支撑后的类。在特征零扩域 $E$ 上，设 $W$ 分离且由 $d$ 维图覆盖，$u,c$ 有有限约化重合集 $s$，其缩放参数 $t$ 的 Jacobian 比率为 $n(w)$。施加基投影后，scaledGraph 与普通图 $(u,c)$ 有同一约化。开子函子的成员关系沿平方零扩张提升。由于 $s$ 之外的域值点无重合，普通图及 scaledGraph 都将 offPoints $s$ 送入 offDiagonal。将 $\widetilde\delta$ 基变换后沿相对自由阿贝尔群的映射拉回，得相对于 $W\setminus s$ 的类 $\xi$。为应用 IsPointSum.map_eq_sum_pointClass，只需核对每个 $w\in s$ 的局部符号及系数。 [带支撑的对角类](/proof/notes?file=src%2FLib%2FCohomology%2FHodge%2FDiagonalClass.lean#l21-exists_diagonal_class)

固定 $w$。在 $(c(w),c(w))$ 附近取目标图 $A$ 与开子函子 $O$，使 $\widetilde\delta$ 为目标坐标差的符号。因为 $u(w)=c(w)$，可取源图 $a$，图中的域点为 $\zeta$，映到 $w$，使图通过 $(u,c)$ 落入 $O$ 且避开 $s\setminus\{w\}$。在该图上以 $\phi,\psi$ 分别表达 $u,c$，记坐标差为 $f_i=\phi(A_i)-\psi(A_i)$，$I=(f_i)_i$。目标图的切出性质及自然性说明，对任一图环的代数映射 $\alpha$，$\alpha$ 杀掉 $I$ 等价于其表示的点重合。特别地 $I\subseteq\ker\zeta$。

在 $\zeta$ 处，杀掉 $I$ 的任一对偶数值切向量都是重合点。重合约化条件使它从约化点延拓，图的单射性使其平方零分量为零。由 exists_mem_colon_of_tangent，存在 $b\in I:\ker\zeta$ 且 $\zeta(b)\ne0$。若某个到域的映射杀掉 $I:\ker\zeta$，它也杀掉 $I$，因而对应 $s$ 中一点。源图避开其余点，故此点为 $w$，并由图的单射性经 $\zeta$ 分解，与 $b$ 的像非零矛盾。由 map_eq_top_iff_fields，冒号理想是单位理想，故 $\ker\zeta\subseteq I$。因此 $f$ 恰切出 $w$，且在此图上避开 $w$ 就避开全部 $s$。 [切向量判据给出的冒号理想元素](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FTangentNakayama.lean#l10-exists_mem_colon_of_tangent)

以源图的 isCohomEquiv_univPoint 将局部等式拉到平方零通用点 $\nu$ 检验。目标坐标差经 scaledGraph 变成 $F$，其基分量为 $f$，平方零分量为 $t\,du-dc$。只要某个 $f_i$ 为单位，提升 $F_i$ 也为单位，因而支撑相容。用 relFreeAb.hom_ext 在生成元上核对相对映射的复合，再由自然性与 witnessed.pull_cocycleClass 将目标符号写成这些 $F_i$ 的符号。标准符号使用 $\nu(f)$，其基分量同为 $f$，平方零分量为 $du-dc$。对每个切向坐标 $j$，将 $\nu$ 在 $\zeta$ 处约化并投影到该平方零坐标。由 HasJacobianRatio，$F$ 的平方零分量模 $\ker\zeta=I$ 是 $Q$ 乘 $\nu(f)$ 的相应分量，且 $\det Q=n(w)$。symbolClass_transformation 给出 $\xi$ 的局部类为 $n(w)$ 倍的 $f$ 的符号，此处基分量的变换矩阵为单位矩阵，平方零分量的为 $Q$。通用点的拉回同构把等式传回原图。 [通用平方零点的上同调等价](/proof/notes?file=src%2FLib%2FCohomology%2FHodge%2FPointClass.lean#l22-etalechartiscohomequiv_univpoint) · [符号类的变换公式](/proof/notes?file=src%2FLib%2FCohomology%2FHodge%2FGrothendieckSymbol.lean#l79-symbolclass_transformation)

对所有 $w$ 成立，故 $\xi$ 满足 IsPointSum。由 IsPointSum.map_eq_sum_pointClass，忘掉支撑即得 $\sum_{w\in s} n(w)\operatorname{cl}(w)$。HodgeH.baseChange_map 及复合的函子性保证这个忘支撑的类等于 $\delta$ 基变换后沿 scaledGraph 的拉回。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FFixedPointFormula.lean&view=source&end=94#L40)

### L96 exists_diagonal_pointClass

取 exists_diagonal_local_terms 的统一类，并在 $E=k$ 时取基变换。对任意 $z$ 和 $u\colon W\to X$，用 $(\mathrm{const}_z,u)$、$t=1$ 和常系数 $n=1$。Jacobian 比率由恒等矩阵实现，因为 $t=1$ 时切向差不变。先令 $W=X,u=1_X$。重合严格要求该点等于常点 $z$ 的像，所以唯一重合为 $z$，在对偶数上也只有其常提升。这给出单点的支撑类，并使沿 $(z,1_X)$ 的拉回等于 $\operatorname{cl}(z)$。再对任意满足题设的 $u,s$ 使用同一公式。由 freeAb.hom_ext 在生成元上核对，$(z,u)$ 是 $(z,1_X)$ 与 $u$ 的复合。因此所得拉回正是 $u^*\operatorname{cl}(z)$，等于 $s$ 中点类之和。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FFixedPointFormula.lean&view=source&end=107#L96)

### L111 pointClass_eq_of_functions_eq

由 exists_diagonal_pointClass，两点类都是同一个对角类沿 $(z,1_X)$ 或 $(z',1_X)$ 的拉回。由 kunneth 及 AddMonoidHom.eqOn_closureM，只需比较两个因子的外积生成元。使用 cup_map 和单位函子与 $X$ 的积同构，拉回外积等于先把第一因子拉至一点，再与不变的第二因子作积。

一点的平方零测试函子由 $(k,\varnothing)$ 表示，因为从这个对象到任意测试对象恰有一个映射。由 projective_and_eval_bijective，其自由阿贝尔函子投射，正次数的 Ext 为零，故第一因子在正次数时两种拉回相同。若第一因子次数为零，用 Abelian.Ext.homEquiv₀ 把它写成自然变换的类，拉回就是复合。由该引理的求值双射，只需在 $(k,\varnothing)$ 比较这两个自然变换。沿 $A\hookrightarrow A\oplus0$ 限制原自然变换，再取 formBasis 的每个坐标，得到 $X\to\mathbb A^1$ 的自然变换，坐标映射的自然性由 repr_withIndex_map。假设使 $z,z'$ 在这些坐标的值相等，由基的外延性得求值相同。这样两种外积拉回一致，遂得点类等式。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FHodge%2FFixedPointFormula.lean&view=source&end=126#L111)
