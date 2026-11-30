# 几何纤维上 Theta 坐标的张成性

### L23 ThetaObject.TorusModel.isRigid_pullback

任取诺特局部环 $B$ 及 $x_0$ 到 $B$ 的拉回 $x$，将底空间态射写成由 $k\to B$ 诱导的谱映射。它与 $\chi$ 复合，使 $x$ 同时是 $y$ 的基变换。由 $x_0$ 上的群概形在域上，`hasConstFunctions_of_isPullback` 给出 $x$ 的全局函数为常数。记 $L_x,L_y$ 为相应线束。由 `eventually_span_coordSection`，可选阈值 $m$，使 $d\ge m$ 时 $L_x^d$ 的坐标张成其截面。选 $c>m$ 且 $c$ 在 $k$ 中非零，这可从 $m+1,m+2$ 中选出，因为两者相差 $1$。于是 $c$ 在 $B$ 中是单位，且可用次数 $c^2$ 的张成性。

记 $M_x=[c]^*L_x$、$M_y=[c]^*L_y$，以 $\Lambda_x,\Lambda_y$ 记沿 $[c]$ 的截面拉回，以 $Q$ 记 $M_y$ 到 $M_x$ 的基变换。令 $S_x,S_y$ 为相应坐标张成空间在 $\Lambda_x,\Lambda_y$ 下的像。乘法 $[c]$ 与基变换相容，故 $Q(S_y)\subset S_x$。由 `Uniformisation.card_torsion`，$y$ 的 $O$-值 $c$-挠截面共有 $c^{2\dim_{\mathbb C}W}$ 个。对每个挠截面 $u$，有 $[c]\circ t_u=[c]$，其中 $t_u$ 是平移，故 $t_u^* M_y=M_y$。把这些平移的拉回相加得 $\tau_y$。在 $x$ 上对这些截面的基变换取同样的和得 $\tau_x$，有 $\tau_x Q=Q\tau_y$。

先证 $\tau_y\theta\in S_y$，其中 $\theta$ 是 $M_y$ 的任意截面。设 $\omega=\tau_y\theta$ 不在 $S_y$。设 $v(z)=\exp(z/c)$，则 $[c]v(z)=\exp(z)$。沿 $v$ 拉回坐标后，对每个周期 $\ell$，$v(z+\ell)=v(z)+v(\ell)$，而 $v(\ell)$ 是 $c$-挠截面。加上它置换求和项，所以 $\omega$ 的图上取值具有原周期格的周期性。将 `exists_theta_of_isSection` 应用于这组坐标和 $\omega$，用均匀化的浸入性及 $z\mapsto z/c$ 的解析性，得到给出 $\omega$ 取值 $f(z)/\theta_i(z)$ 的同型 theta 函数 $f$，条件是 $\theta_i(z)\ne 0$。

若原坐标张成空间中的截面 $w$ 的 theta 函数是 $\beta f$，其中 $\beta\in O$，在 $v(z)$ 的泛纤维点比较各图，得到 $\Lambda_y w=\beta\omega$。这里用 `isSeparatingFamily_atGeneric` 与 `H0_ext`，由 $\exp$ 的满射性及 $z\mapsto z/c$ 的满射性把这些图上的等式延到全体截面。若 $\beta$ 是单位，便有 $\omega\in S_y$。同一论证取 $w=0,\beta=1$ 说明 $f\ne0$。坐标张成空间在对偶格的平移提升下稳定，且 theta 结构给出 `exists_sections_of_translation_stable` 所需的单位阶数及对偶格条件。该引理给 $\gamma\ne0$ 和上述空间中的截面 $w$，其 theta 函数是 $\gamma f$，且 $w$ 在任意域值点的对偶格平移轨道上不会处处消失。

由赋值环性质，$\gamma$ 或 $\gamma^{-1}$ 来自 $O$。若 $\gamma=\beta$ 来自 $O$，上面的比较给 $\Lambda_y w=\beta\omega$，所以 $\beta$ 在剩余域中为零。在 $v(z)$ 的剩余域像处取值，就得到 $w$ 在 $\exp(z)$ 的剩余域像处各图都为零，特别是在零截面剩余域像的整个对偶格轨道上。这与 $w$ 的轨道性质矛盾。若 $\gamma^{-1}=\beta$ 来自 $O$，则 $\beta w$ 给出的函数是 $f$，因此 $\Lambda_y(\beta w)=\omega$，也矛盾。故 $\tau_y\theta\in S_y$，进而 $\tau_x Q(\theta)\in S_x$。

由平行四边形律 `pull_nsmul_eq_sq_smul`，$M_y$ 与 $L_y^{c^2}$ 的 Picard 类相同，所以有沿恒等的截面提升 $\Phi:H^0(L_y^{c^2})\to H^0(M_y)$。把它与 $Q$ 复合，在 $x$ 上取反方向的同类提升 $\Psi:H^0(M_x)\to H^0(L_x^{c^2})$。由于 $x$ 的全局函数为常数，`IsSectionLift.exists_eq_smul` 说明通常的基变换拉回是 $\Psi Q\Phi$ 的一个 $B$-标量倍。每个从 $y$ 拉回的次数 $c^2$ 坐标都落在 $\Psi(\tau_x^{-1}(S_x))$ 中。这些坐标张成 $H^0(L_x^{c^2})$，且 $\Psi$ 由 `IsSectionLift.injective` 单射，故 $\tau_x(H^0(M_x))\subset S_x$。

最后，任取 $\sigma\in H^0(L_x)$。$\Lambda_x\sigma$ 在每项平移下不变，所以 $\tau_x(\Lambda_x\sigma)=c^{2\dim_{\mathbb C}W}\Lambda_x\sigma$。由 `finite_flat_surjective_smul`，$[c]$ 有限、平坦且满射，故 $\Lambda_x$ 也是单射。又 $c^{2\dim_{\mathbb C}W}$ 是 $B$ 中的单位，由该等式和右端属于 $S_x$ 得 $\sigma$ 在原坐标张成空间内。这与常函数性质一起给出所需刚性。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaGroup%2FRigidFibres.lean&view=source&end=77#L23)
