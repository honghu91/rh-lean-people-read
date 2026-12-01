# Theta 坐标、挠点与 Appell–Humbert 唯一性

### L17 ThetaObject.IsRigid

对于每个 Noether 局部环 $B$ 和沿给定基映射拉回 $x$ 得到的对象 $y$，要求其阿贝尔概形满足 `HasConstFunctions`，并要求由射影嵌入得到的坐标截面在 $B$ 上张成整个截面模。这两项定义刚性。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FThetaCoords.lean&view=source&end=20#L17)

### L22 ThetaObject.obj_isThetaStructure

把 $x$ 的水平点沿 $D.T$ 到水平挠子的包含限制到相应 Lagrange 子群。对底环为局部环的群概形基变换应用 $X$ 的 `theta_law`，得到一个见证及其 `IsThetaStructure` 性质。取该存在命题的见证所附的性质即所求。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FThetaCoords.lean&view=source&end=25#L22)

### L35 card_torsionBySet_adelicTorsion

令 $\mathcal O=\mathcal O_E$。`frameTorsionClass` 在单位框架处是从 $E^n$ 到 adelic 挠模的满射，核为 $\mathcal O^n$。一个列向量的像被 $I$ 杀掉，当且仅当对每个 $a\in I$，其各坐标乘 $a$ 后均在 $\mathcal O$。由非零分式理想的 `mem_inv_iff`，这正是向量属于 $(I^{-1})^n$。故题中挠子模可写为 $(I^{-1}/\mathcal O)^n$。因 $I$ 非零可逆，`FractionalIdeal.quotientEquiv` 用 $I^{-1}I=\mathcal O$ 识别 $I^{-1}/\mathcal O$ 与 $\mathcal O/I$ 的基数。后者是绝对范数 $N(I)$，逐坐标取积即 $N(I)^{\#n}$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FThetaCoords.lean&view=source&end=46#L35)

### L57 ThetaObject.finite_flat_surjective_smul

令 $N$ 为主理想 $(a)$ 的绝对范数。由 $a\ne0$ 得 $N\ne0$，且 $N\in(a)$，所以有 $c$ 使 $ac=N$。乘 $N$ 在阿贝尔概形上满射，见 `IsAbelianScheme.nsmul_surjective`。它拉回极化的 Picard 类得到 $N^2$ 倍，`locallyQuasiFinite_of_pull_picClass` 给出局部拟有限性。将乘 $N$ 写为先乘 $a$ 后乘 $c$，推出乘 $a$ 局部拟有限。交换两因子，则由复合满射推出乘 $a$ 满射。应用局部基环上的 `finite_flat_of_quasiFinite`，得到乘 $a$ 有限、平坦且满射。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FThetaCoords.lean&view=source&end=64#L57)

### L68 ThetaObject.exists_apply_eq_of_torsion

取正整数 $m$ 杀掉 $y$，令 $I=(m)\subseteq\mathcal O_E$。$f$ 在被 $I$ 杀掉的 adelic 挠子模上给出到阿贝尔簇 $m$ 挠点的单射，因为它 $\mathcal O_E$ 线性。由复均匀化的 `card_torsion`，后者有 $m^{2d}$ 个点，其中 $d=\operatorname{abelianDim}(E,D.\mathrm{Index})$。前者由 `card_torsionBySet_adelicTorsion` 有 $N(I)^{\#D.\mathrm{Index}}$ 个点。而 $N((m))=m^{[E:\mathbb Q]}$，CM 域的次数为无穷处数的两倍，故该基数也是 $m^{2d}$。两个有限类型之间的等基数单射为双射，所以 $y$ 有原像。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FThetaCoords.lean&view=source&end=77#L68)

### L89 Uniformisation.atGeneric_add

指数映射 `expMap` 是加法映射，故 $u.\mathrm{expMap}(z+a)=u.\mathrm{expMap}(z)+u.\mathrm{expMap}(a)$。后一个加法就是在第一点上应用由第二点定义的平移。取其一般纤维上的点，得到题述复合等式。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FThetaCoords.lean&view=source&end=90#L89)

### L96 HasThetaCoords.pull

拉回保持线性系统。把 $(B,\chi)$ 沿 $F$ 拉回时，实部对称性直接传递，乘子的单位范数与半特征关系因 $F(L')\subseteq L$ 可在 $F(l),F(m)$ 上使用原条件，且 Riemann 形式也逐项拉回。每个 $\theta_i\circ F$ 复可微，其格变换律由原律在 $F(z+l)=Fz+Fl$ 上给出。最后，$e(Fz)=f\circ e'(z)$ 这一兼容性说明原来的齐次坐标公式正是新点上拉回线性系统的公式。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FThetaCoords.lean&view=source&end=99#L96)

### L103 HasThetaCoords.pow

$m$ 次幂线丛的图由 $m$ 个坐标图的交给出，转移函数取对应乘积，故仍是线性系统。由 `IsAppellHumbert.nsmul`，系数型是 $(mB,\chi^m)$。各坐标的 $m$ 重乘积复可微。变换时，每个因子乘同一 $\chi(l)\exp(B(l,z)+B(l,l)/2)$，所以总因子是它的 $m$ 次幂。一个坐标乘积非零当且仅当所有因子非零，且在对应图内的坐标比为各因子比的积，故也给出所需齐次坐标。$m=0$ 时这些乘积均为空积 $1$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FThetaCoords.lean&view=source&end=106#L103)

### L108 HasThetaCoords.pull_translate

拉回保持线性系统。由 `IsAppellHumbert.shift` 与 `thetaShift_mem`，$B$ 不变，平移后的乘子是 $l\mapsto\chi(l)B.\mathrm{riemannPhase}(l,a)$，而各坐标由 `thetaShift` 给出。它在 $z$ 的坐标向量就是 $\theta(z+a)$ 乘同一个非零指数。由 $e(z+a)=f\circ e(z)$ 的给定兼容性，以及齐次坐标可整体乘单位，这正是拉回线丛的齐次坐标。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FThetaCoords.lean&view=source&end=110#L108)

### L114 HasThetaCoords.mul

张量积线丛的图和过渡函数取自两线性系统的逐对乘积，故仍是线性系统。`IsAppellHumbert.add` 把类型合成 $(B+B',\chi\chi')$。由 `thetaSpace.mul`，两 theta 函数的乘积具有该类型。对每个 $z$，两个坐标族的逐对乘积又给出张量积线丛的齐次坐标。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FThetaCoords.lean&view=source&end=115#L114)

### L120 HasThetaCoords.exists_theta_of_isSection

在每个 $z$ 选一个含 $e(z)$ 的乘积图 $(i,a)$。由齐次坐标条件，该图等价于 $\theta_i(z)\ne0$ 与 $\theta'_a(z)\ne0$，定义
$$
G(z)=w_{ia}(e(z))\,\frac{\theta_i(z)}{\theta'_a(z)}.
$$
若另一个图 $(j,b)$ 也含该点，$w$ 的截面条件给出从 $w_{jb}$ 到 $w_{ia}$ 的过渡因子 $(\theta_j/\theta_i)(\theta'_a/\theta'_b)$。将它代入上式就得到用 $(j,b)$ 写的相同值。故 $G$ 与选图无关，且在任意所需图内可解出 $w_{ia}=G\theta'_a/\theta_i$。

由于 $e$ 全纯，固定一个含 $e(z)$ 的图后，附近的点仍在该图内，而且 $w_{ia}\circ e$ 全纯。$\theta_i,\theta'_a$ 全纯且分母在该点非零，所以该局部表达式在 $z$ 复可微。对 $l\in L$，theta 变换因子非零，故可在同一坐标图比较 $z$ 与 $z+l$。$w$ 的值按假设保持，$\theta_i$ 与 $\theta'_a$ 的变换因子相除给出
$$
\frac{\chi(l)}{\chi'(l)}
 \exp\bigl((B-B')(l,z)+(B-B')(l,l)/2\bigr).
$$
因此 $G$ 属于题述 theta 空间。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FThetaCoords.lean&view=source&end=128#L120)

### L134 HasThetaCoords.riemannForm_eq_of_isFrame

由 $e$ 的 $L$ 周期性，处处为单位的截面 $w$ 沿 $e$ 周期。应用截面的 theta 表示，将它写成 $G\theta'_a/\theta_i$。每个 $e(z)$ 都有两坐标非零的共同图，且 $w$ 在该图的值非零，所以 $G(z)\ne0$。将 Appell–Humbert 的无零点判据用于差型 $(B-B',\chi/\chi')$ 及全秩格。它给出差 Riemann 形式为零，$\chi/\chi'$ 在 $L$ 上恒为 $1$，并给出 $G(z)=G(0)\exp((B(z,z)-B'(z,z))/2)$。原乘子在格上为单位，故两者相等。将公式代回截面表达式，取 $c=G(0)$。 [截面在 theta 坐标中的表示](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FThetaCoords.lean#l120-hasthetacoordsexists_theta_of_issection) · [无零点的 Appell–Humbert 截面](/proof/notes?file=src%2FLib%2FShimura%2FComplexTheta%2FThetaDimension.lean#l91-isappellhumberteq_exp_of_ne_zero) · [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FThetaCoords.lean&view=source&end=141#L134)
