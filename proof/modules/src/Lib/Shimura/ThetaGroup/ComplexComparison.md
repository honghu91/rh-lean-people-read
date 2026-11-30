# 截面的 Theta 求值、换位子和轨道非消失

### L18 isSeparatingFamily_atGeneric

从泛点的拉回和光滑性得到 $A$ 约化。基环的泛点稠密。固有性给 `bijective_restrict_genericPt`，即泛纤维复点与整数环截面之间的双射。因为 $s$ 穷尽截面，对应复点穷尽泛纤维的复点。对基环的稠密泛点使用 `IsDenseFamily.of_fibres`，得复点族在 $A$ 中稠密。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FComplexComparison.lean&view=source&end=21#L18)

### L23 HasThetaCoords.holomorphicAt

theta 函数由处处复可微得到局部解析性。给定的 theta 坐标在各复点处就是相应的齐次坐标。因为 $L$ 是射影嵌入，`HolomorphicAt.of_isHomogCoords` 以这些解析坐标给泛纤维点族的全纯性。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FComplexComparison.lean&view=source&end=26#L23)

### L35 exists_theta_evaluation

对每个 $z$ 选一个 $\theta_i(z)\ne0$ 的图 $i$，令 $T(r)(z)=\theta_i(z)r_i(s(z))$，点取泛纤维。求值和乘该固定标量是 $O$ 线性的。对任一其他 $\theta_j(z)\ne0$ 的图，截面粘合式和 theta 坐标的过渡比值说明乘积相同。所以 $T(r)=g$ 等价于在每个这样的图中 $r_i=g/\theta_i$。坐标截面的过渡比值给 $T(X_i)=\theta_i$。

若族来自一致化，L18 给泛纤维点族分离。由上述求值式，两截面若有相同 $T$ 像，在各图中沿族相等。由 `IsSeparatingFamily.pointFn_ext` 和截面外延性得它们相等。给定平移提升 $\Phi$，其标架比较 $L$ 与平移拉回束。对原坐标及平移坐标应用 `riemannForm_eq_of_isFrame`，得到标架的取值为一个常数乘坐标商及 theta 平移所需的指数因子。将其与 $\Phi$ 的截面取值公式相乘，得到 $T(\Phi r)=c\,\operatorname{thetaShift}_a(T(r))$ 对全部 $r$ 成立。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FComplexComparison.lean&view=source&end=48#L35)

### L55 lift_commutator_iff_weil_pairing

对 $L^m$ 用 L35 的单射 $T$。两个提升经 $T$ 变为相应 theta 平移的常数倍。由 `thetaShift_comm`，交换二者的比例为 $mB$ 的 Riemann 相位，故若 $c$ 的复像等于相位，则所有截面等式在 $T$ 下成立，由单射性还原。反过来，在 $0$ 取 theta 值非零的坐标截面。它的 $T$ 像非零，两平移提升均单射，故反序复合后其 $T$ 像仍非零。对该截面比较给定比例与相位公式，消去该非零函数，得 $c$ 的复像等于相位。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FComplexComparison.lean&view=source&end=63#L55)

### L69 exists_sections_of_translation_stable

用 L35 的 theta 求值单射 $T$。对偶格中每个 $a$ 选一个保持 $N$ 的平移提升 $\Phi_a$，经 $T$ 后为 $c(a)\operatorname{thetaShift}_a$。选 $u(0)$ 所在的图 $p$，其 theta 值在 $0$ 非零。$\Phi_a\Phi_{-a}$ 提升恒等，标架在这个整数环截面上的取值为单位。对图 $p$ 的坐标截面在 $0$ 比较该复合的标架公式和两 theta 平移的复合公式，得 $c(a)c(-a)$ 正是这个单位的复像。

用 `exists_proportional_orbit_lattice`，结合正性、$na$ 在原格中和 $n$ 可逆，得到共同倍数 $\gamma\ne0$。其结论是对任一在所有 $\Phi_a$ 下稳定的截面子模，经 $T$ 识别后，包含所有原坐标截面等价于包含全部 $\gamma f_j$ 的截面原像。应用于 $N$ 得截面 $r_j$，并由 L35 给取值公式。

若某一域值点的对偶格轨道上这些 $r_j$ 全部消失，令 $Z$ 为在该整条轨道上消失的截面子模。它在每个 $\Phi_a$ 下稳定。落在图内时，提升把取值写成轨道上下一点的值乘标架因子。落在图外则该坐标的值本来为零。于是 $Z$ 包含所有 $r_j$，由同一轨道格结论也包含所有坐标截面。但选含轨道基点 $t$ 的一张图，在这张图中的同指标坐标在 $t$ 处取值为 $1$，矛盾。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FComplexComparison.lean&view=source&end=92#L69)
