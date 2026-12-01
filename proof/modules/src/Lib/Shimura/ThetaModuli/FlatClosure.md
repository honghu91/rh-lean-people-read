# 分离点族、线性系与平坦闭包

### L21 isSeparatingFamily_stalk

令 $P=A\times_S\operatorname{Spec}\mathcal O_{S,s}$，$\pi:P\to A$ 为第一投影。$\pi$ 是平坦的局部化基变换，在点上为拓扑嵌入，且在局部环上满射。平坦性使局部环映射也单射，故 $P$ 的各局部环约化，$P$ 约化。

给定 $y\in P$，$z(\pi y)$ 泛化 $s$。在有限个 $x_w$ 的基底像中，可取 $s$ 的一个邻域剔除所有不泛化 $s$ 的像，因为 $s$ 在这些点各自的闭包之外。这个邻域也含 $z(\pi y)$。结合 $z$ 连续及 $x_w$ 稠密，基底像泛化 $s$ 的那些 $x_w$ 在 $\pi y$ 附近仍稠密于 $\pi y$。对每个这样的 $w$，把泛化给出的局部环映射与 $x_w$ 在其基底像的取值复合，得 $\psi:\mathcal O_{S,s}\to\mathbb C$，满足 $\operatorname{Spec}(\psi)$ 到 $S$ 的复合为 $x_w\gg z$。拉回泛性质给出 $x_w$ 的提升。用 $\pi$ 是拓扑嵌入，把 $\pi y$ 的闭包归属拉回到 $y$，故所有提升构成分离点族。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FFlatClosure.lean&view=source&end=30#L21)

### L32 stalk_eq_zero_of_dense

对 $A=S,z=\mathrm{id}_S$ 应用 isSeparatingFamily_stalk，得各 $\xi_i$ 的提升在 $S\times_S\operatorname{Spec}\mathcal O_{S,x}$ 上分离正则函数。将 $a$ 通过第二投影看作正则函数，在由 $\psi$ 给出的提升处其值为 $\psi(a)$，由假设等于零。用 pointFn_ext 推广到所有测试点，取第二投影的逆这个泛点，读出 $a=0$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FFlatClosure.lean&view=source&end=35#L32)

### L42 IsSeparatingFamily.prod

由 $y_w$ 分离 $B$ 知 $B$ 约化。$A,B$ 在局部 Noetherian 的 $S$ 上局部有限型，因此也局部 Noetherian。对 $A$ 的任一不可约分支的泛点，约化性使其局部环为域。基底局部环通过平坦局部同态单射到该域，自己也是域。由 stalk_eq_zero_of_dense 应用于 $1$，此基底局部环有一条到 $\mathbb C$ 的环映射，否则会有 $1=0$。于是它是特征零的完美域，泛点的域扩张形式光滑，故泛点都在相对光滑开集 $U$ 中。$U\to A$ 稠密，由 $A$ 约化得概形意义下占优。沿平坦投影 $A\times_S B\to A$ 基变换仍概形占优，而 $U\times_S B$ 在约化的 $B$ 上光滑，故约化。这推出 $A\times_S B$ 约化。

投影到 $B$ 是开映射，因为局部有限型平坦态射在这里普遍开。故落在某个 $y_w$ 上的点在积中稠密。任取这样的点，它来自 $A\times_S\operatorname{Spec}\mathbb C$ 沿 $\eta(w)$ 的纤维。该纤维内提升的 $e_w(v)$ 稠密，向积的连续映射将它们送到 $(e_w(v),y_w)$。因此这些点之闭包包含上述稠密子集，从而等于全积。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FFlatClosure.lean&view=source&end=56#L42)

### L66 exists_isLinearSystem

记 $m_a=w(\mathrm{false},a)$，$v_a=w(\mathrm{true},a)$。对每个坐标，选出把 $v$ 局部写成 $m$ 的坐标和乘正则系数的邻域及表达式。将 $M$ 的开覆盖与这些邻域同时细化，所得线丛 $L$ 仍代表 $M$ 的类。在基本指标为 $i$ 的精细开图内，将表达式中的 $m_{a,e(q)}$ 换成正则转移函数 $M_{i,e(q)}$，得局部截面 $\sigma_j$。在该图的每个 $\xi_a$ 上，$m_{a,i}\ne0$，这些局部值恰为 $v_{a,j}/m_{a,i}$。在交集上比值按 $M$ 的转移函数变换，故由分离族的 pointFn_ext，局部截面在整个交集满足粘合等式。

在精细开图的任意域值点附近，用反向局部表达式将第 $i$ 个 $m$ 坐标写成 $v$ 坐标和乘正则系数。在该邻域的 $\xi_a$ 上除以 $m_{a,i}$，得到相应的 $\sigma_j$ 组合等于 $1$。由 pointFn_ext，同样的等式在该域值点成立，于是这些截面无共同零点。exists_picClass_eq_pull_hyperplane 给出它们定义的射影映射，取超平面线丛的拉回为 $N$，则是线性系且与 $M$ 同类。在 $\xi_a$ 处的坐标为 $(v_{a,j}/m_{a,i})_j$，乘回单位 $m_{a,i}$ 得到 $v_a$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FFlatClosure.lean&view=source&end=80#L66)

### L86 IsCutOutAt

任取各线丛 $P_a$ 的开图指标 $l(a)$，只考虑点 $t$ 同时落在这些开图中的情形。对每个坐标 $c$，把 $Z$ 中满足 $v_c\ne0$ 的向量逐个除以 $v_c$，取在所得向量处求值的各环同态的核之交。要求这个理想满足 IsCutOut，其给定坐标列是在 $t$ 处求值的各 $P_a$ 转移函数 $(P_a)_{l(a),j}$，其余参数为 $r,i,\sigma,c$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FFlatClosure.lean&view=source&end=88#L86)

### L94 exists_flat_closure

先用有限子族 $\eta(j(a))$ 上的向量 $\theta(j(a),v)$。逐一选一个非零坐标，由 ProjSpace.exists_isHomogCoords 在 $\mathbb P^J_S$ 上构造相应点。取这些点的约化闭包 $A$，得稠密提升 $x_0(a,v)$ 以及超平面线丛的拉回 $N$。记 $z:A\to S$，$N$ 给出其射影嵌入，提升仍具有给定的齐次坐标。

对任意仿射基变换 $b:\operatorname{Spec}R\to S$ 和坐标 $c$，由 exists_affine_chart 取满射 $u_{b,c}:R[X_j]\to$ 第 $c$ 个开图的环。多项式系数来自 $R$，$X_j$ 映为 $N$ 的转移函数。对任意 $\varphi:R[X_j]\to C$，有 $\ker u_{b,c}\subseteq\ker\varphi$ 当且仅当 $\varphi$ 能从该开图的一个 $C$ 值点读出，基底映射由其在系数环上的限制给出，坐标值为 $\varphi(X_j)$。正向用满射的商分解，反向由在点处求值即得。

设 $t:\operatorname{Spec}k\to S$ 满足 IsCutOutAt，对应向量集为 $Z$，$p$ 是其像，$b$ 为 $\operatorname{Spec}\mathcal O_{S,p}\to S$。将每个 $P_a$ 在整个 $\operatorname{Spec}\mathcal O_{S,p}$ 上选一个开图，继而限制到 $t$ 和每个经过该局部谱的 $\eta(j(a))$。在第 $c$ 个开图中，$f\in\ker u_{b,c}$ 当且仅当对每个这样的复值点，系数特化后的 $f$ 在 $\theta(j(a),v)_c\ne0$ 的归一化坐标处都消失。向前由开图的求值公式。向后，isSeparatingFamily_stalk 给出 $x_0(a,v)$ 的提升分离正则函数，故图中的 $u_{b,c}(f)$ 与零相同。底环元素也由这些复值点检测为零，这是 stalk_eq_zero_of_dense。

将核的刻画、$1<r$、IsCutDegree 及各点的 IsCutOutAt 代入切出理想的平坦性引理。每个 $u_{b,c}$ 的商环对 $\mathcal O_{S,p}$ 平坦。把核沿系数环映到 $k$ 所得的理想是 $Z$ 的归一化求值核之交。这个特化理想也等于 $\ker u_{t,c}$：由开图的点判据，对从 $k[X_j]$ 到任意目标环的同态，杀掉这两个理想都等价于同一个开图点位于 $t$ 上且具有给定坐标。分别取两个商映射即得理想相等。所以沿 $t$ 的纤维开图约化，因为理想是到域的求值核之交。局部谱上的各图平坦，故基变换态射平坦。对 $A$ 的任意点，使用假设将其基底像特化到这样一个 $t$ 的像。原点来自相应的局部谱基变换，投影在该点的局部环上为同构，故 $z$ 的各局部环映射平坦。 [切出理想的平坦性和特化公式](/proof/notes?file=src%2FLib%2FShimura%2FThetaModuli%2FCutOutIdeals.lean#l64-map_eq_and_flat_of_iscutout)

对任意 $n,v$，取 $\theta(n,v)$ 的一个非零坐标 $c$。已证的纤维核被归一化坐标的求值杀掉，故开图点判据给出 $\eta(n)$ 上的点 $e(n,v)$，再乘回该非零坐标即得齐次坐标 $\theta(n,v)$。这些点在纤维中稠密。若某点在闭包外，取包含它而避开闭包的开图基本开集 $D(f)$，并将 $f$ 提升成多项式。它在该图内所有给定点处消失，所以属于求值核之交，即属于 $\ker u_{\eta(n),c}$，与基本开集包含该点矛盾。纤维约化性已有证明，对每次给定的几何特化亦然。最后，在最初有限子族上的点由射影嵌入和齐次坐标的唯一性等于原稠密提升，故全部 $e(n,v)$ 在约化的 $A$ 中构成分离族。 [Lean 源码](/?file=src%2FLib%2FShimura%2FThetaModuli%2FFlatClosure.lean&view=source&end=148#L94)
