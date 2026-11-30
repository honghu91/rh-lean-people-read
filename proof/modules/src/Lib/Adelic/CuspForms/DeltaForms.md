# Schur 作用的范数界与离散双陪集上的形式

先用 Weyl Gram 矩阵计算矩形 Schur 算子的范数界。再考虑有理群的左协变与开层的右特征条件。满足两种条件的形式由双陪集代表上的值决定。稳定子平凡时，每个代表上的值都可以用 delta 形式独立指定。 [Weyl Gram 矩阵及其正定性](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean#l177-weylgram_posdef)

### L26 SmoothForm

设 $e:\Gamma\to G$ 是群同态，$\rho$ 是 $\Gamma$ 在 $W$ 上的表示。光滑形式为函数 $\phi:G\to W$，要求 $\phi(e(\gamma)g)=\rho(\gamma)\phi(g)$，且右平移稳定子开。它是有理左协变函数子空间与光滑函数子空间的交。 [Lean 源码 · 定义同时满足左协变与右光滑性的子空间](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean&view=source&end=26#L24)

### L29 smoothFormRep

右乘 $a$ 把 $\phi$ 变为 $g\mapsto\phi(ga)$。它与左乘 $e(\gamma)$ 交换，并将右稳定子变成共轭的开子群。因此右正则表示可限制到 L26 的空间。 [Lean 源码 · 将右正则表示限制到光滑协变子空间](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean&view=source&end=31#L28)

### L36 PolyRep.schur_conjTranspose_weylGram_schur

设源、目标秩适配，$w,z$ 是从源到目标的复矩形矩阵族。记 $G,G'$ 为两侧 Gram 矩阵，$D(Y)$ 为矩形代换出现的满高度行列式乘积。对源向量 $\xi$，考虑目标多项式 $p=\operatorname{toPoly}'(S_\kappa(z)\xi)$，其基坐标是 $G'S_\kappa(z)\xi$。

现在对 $p$ 作 $\bar w$ 行代换。按矩形 Schur 基展开，所得基坐标是 $S_\kappa(w)^*G'S_\kappa(z)\xi$ 乘公共因子 $D(Y)$，因为 $S_\kappa(\bar w)=\overline{S_\kappa(w)}$。另一方面，先按 Weyl 核的代换公式写 $p$，再作 $\bar w$ 代换，得到复合矩阵 $z^{\mathsf T}\bar w=(w^*z)^{\mathsf T}$。满高度因子变成

$$
D((w^*z)^{\mathsf T}Y)
=\left(\prod_\tau\det(w_\tau^*z_\tau)^{d_\tau}\right)D(Y).
$$

源多项式的等秩代换给 $G S_\kappa(w^*z)\xi$。比较两个展开，消去正则多项式 $D(Y)$，由基独立性与 $\xi$ 任意，得

$$
S_\kappa(w)^* G' S_\kappa(z)
=\left(\prod_\tau\det(w_\tau^*z_\tau)^{d_\tau}\right)G S_\kappa(w^*z).
$$

[Lean 源码 · 用 Gram 作用的多项式形式比较复合代换](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean&view=source&end=41#L33) · [Schur 作用在 Weyl 多项式上的转置代换](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FGram.lean#l120-topoly_schur)

### L46 weylNormSq_schur_le

设 $A_\tau=z_\tau^*z_\tau$。它正半定，可用酉矩阵把它对角化。将它的特征值从大到小排为 $\rho_{\tau,i}\ge0$，于是

$$
\sum_i\rho_{\tau,i}=\operatorname{tr}(A_\tau)
=\sum_{a,b}|z_\tau(a,b)|^2.
$$

由 L36，$S_\kappa(z)\xi$ 的 Gram 平方范数可用 $S_\kappa(A)$ 在源端计算，并乘 $\prod_\tau\det(A_\tau)^{d_\tau}$。在酉特征基中，等秩 Schur 的酉作用保持 Gram 型。对于对角 $A$，$S_\kappa(A)$ 对角且非负，和 $G$ 交换。若其对角系数至多为 $M$，则 $G(MI-S_\kappa(A))$ 正半定，故该项至多为 $M$ 乘源向量的 Gram 平方范数。 [Lean 源码 · 取非负特征值排序并将 Gram 估计移到对角形式](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean&view=source&end=65#L43)

对一个填表的高度 $h$ 列，所用行互异，所以其对应的特征值乘积不超过最大的 $h$ 个特征值之积。将这条界对全部列相乘，并乘行列式因子。位点 $\tau$ 的第 $i$ 个特征值的总幂次为 $d_\tau+\sum_{i<h<n_\tau}\kappa_\tau(h)$。由秩适配，这等于目标图形权 $\lambda_\tau(i)$。因此

$$
\|S_\kappa(z)\xi\|_{G'}^2
\le \left(\prod_{\tau,i}\rho_{\tau,i}^{\lambda_\tau(i)}\right)\|\xi\|_G^2.
$$

[Lean 源码 · 对每列用最大的特征值积，再加上满高度指数](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean&view=source&end=71#L66) · [填表单列行指标互异](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FHook.lean#l18-tableau_col_injective)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean&view=source&end=71#L46)

### L77 levelSpace_smoothFormRep_apply

在层 $(K,\chi)$ 中，右乘 $k$ 使函数值乘以 $\chi(k)$。再用 $\Gamma$ 的左协变性，得到 $\phi(e(\gamma)gk)=\chi(k)\rho(\gamma)\phi(g)$。 [Lean 源码 · 组合层空间的右特征与光滑形式的左协变](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean&view=source&end=78#L77)

### L82 eq_of_eq_on_class_reps

给双陪集 $e(\Gamma)\backslash G/K$ 选代表 $r_c$。任意 $g$ 可写成 $e(\gamma)r_ck$。由 L77，形式在 $g$ 的值由它在 $r_c$ 的值确定。因此若两个形式在全部代表上一致，它们处处一致。 [Lean 源码 · 写成双陪集分解后比较两处值](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean&view=source&end=85#L80)

### L87 平凡字符的局部平凡性

平凡字符在每个群元上取值 $1$，所以在恒等元邻域内当然恒为 $1$。 [Lean 源码 · 以恒等式给出局部平凡条件](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean&view=source#L87)

### L91 mem_smoothFunctions_of_eigen

设 $K$ 开，$\chi$ 在 $K$ 的恒等元邻域内恒为 $1$。若 $f(gk)=\chi(k)f(g)$，该邻域就包含在 $f$ 的右稳定子中。因为 $K$ 开，它也是 $G$ 的一个恒等元邻域。含有恒等元邻域的子群开，故 $f$ 光滑。 [Lean 源码 · 将字符的单位邻域包含在右稳定子内](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean&view=source&end=93#L89)

### L99 deltaForm

设 $e$ 单射且满足有限型条件。对给定 $x\in G$、$v\in W$，定义

$$
\delta_{x,v}(y)=
\sum_{\gamma:\,k_\gamma\in K}\chi(k_\gamma)\rho(\gamma)v,
\qquad k_\gamma=x^{-1}e(\gamma)^{-1}y.
$$

求和指标等价于 $y=e(\gamma)xk_\gamma$。若 $y$ 不在该双陪集，求和为空。若在其中，有一个分解后，其余 $\gamma$ 形成对应稳定子的一份陪集。稳定子有限，故和有限。

将 $y$ 换成 $yk$ 时，每个 $k_\gamma$ 右乘 $k$，求和值乘以 $\chi(k)$。将 $y$ 换成 $e(\eta)y$ 时，令 $\gamma$ 换成 $\eta\gamma$，所得多一个左作用 $\rho(\eta)$。由 L91，前一个等式及字符局部平凡性给光滑性。各项对 $v$ 线性，因此构成取值于层空间的线性映射。 [Lean 源码 · 通过有限转运元求和，分别验证左右变换律](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean&view=source&end=105#L97)

### L109 freeLevelEquiv

若所有双陪集稳定子平凡，$\delta_{r_c,v}$ 在其代表 $r_c$ 处只有 $\gamma=1$ 的项，故值为 $v$。在任何其他代表处均为零。于是给每个双陪集赋值 $v_c$ 后，有限和 $\sum_c\delta_{r_c,v_c}$ 实现所给的全部值。L82 给出唯一性，所以评价映射和这个构造互为线性逆。 [Lean 源码 · 用 delta 形式在各代表上的值构造评价映射的逆](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean&view=source&end=115#L107)

### L122 classSum_deltaForm

设 $L(y)$ 为加法泛函，且在 $y=e(\gamma)xk$ 时有 $L(y)(\chi(k)\rho(\gamma)v)=L(x)(v)$。于是对 $\delta_{x,v}(y)$ 中每个转运元对应的项，应用 $L(y)$ 后都得到同一个数 $L(x)(v)$。在支撑双陪集的代表处，此数重复的次数是稳定子阶数。类和在该处乘以稳定子阶数倒数，恰好抵消。其他双陪集贡献为零，所以类和为 $L(x)(v)$。 [Lean 源码 · 只保留支撑双陪集，并消去转运元数目与稳定子权](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean&view=source&end=127#L119)

### L131 finite_levelSpace_smoothFormRep

由 L82，层空间单射进双陪集上的 $W$ 值函数空间。有限型条件使双陪集数有限，且 $W$ 有限维，故这个函数空间有限维。于是其子空间，即原层空间的像，也有限维。 [Lean 源码 · 用评价的单射从有限乘积取得有限维性](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean&view=source&end=132#L131)

### L134 finrank_levelSpace_smoothFormRep

若稳定子平凡，L109 识别层空间与双陪集上的全部 $W$ 值函数。后者是每个双陪集一份的有限维空间 $W$ 的乘积，所以维数为双陪集数乘 $\dim W$。 [Lean 源码 · 沿评价同构计算有限乘积的维数](/?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean&view=source&end=136#L134)
