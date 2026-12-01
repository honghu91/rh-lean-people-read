# 近项的子格估计、幺幂逼近与框架算术

记 $o=\varrho$、$n=o+1$、$k=|\kappa|$、$f=|\Sigma_\infty(E)|$，$F=(e_0,\ldots,e_{o-1},z)$，$J$ 为有理标准形式，$Z(\gamma)=F^*J\gamma F$。近项由一对同时落在框架盒与截断区的无穷位点见证。下面先估计正定子格与其正交补，再说明有限位同余怎样约束框架。 [框架与无穷位换基](/proof/notes?file=src%2FNew%2FFilling%2FSetup.lean) · [近项定义](/proof/notes?file=src%2FNew%2FFilling%2FCrudeBoundDefs.lean#l106-fillingboxedpoints "从这组定义或引理的第一条中文小节开始")

子格判别式从本原格基的 Gram 行列式计算。无穷位的配对界则来自移动框架向量的范数。 [格基和判别式](/proof/notes?file=src%2FNew%2FFilling%2FGramLiouville.lean#l49-fillingsublatticebasis) · [框架配对的范数界](/proof/notes?file=src%2FNew%2FRealPlace%2FFrameNorm.lean#l92-norm_realframegram_le_mul)

## Siegel 引理与子空间判别式倒数和

### L27 Filling.siegel_lemma

取正定空间 $E^k$，有限阿代尔酉矩阵 $u$ 和相应格 $L=E^k\cap u\widehat{\mathcal O}^{\,k}$。设 $V\subseteq E^k$ 的余维为 $s$，$d=\operatorname{disc}(L\cap V)$。取 $V$ 和 $V^\perp$ 的有理基，并分别在有限位选系数基，使它们在 $u^{-1}$ 坐标下成为整格的本原列。记 $Y$ 为 $V^\perp$ 的有理基矩阵，$a\in\mathrm{GL}_s(\mathbb A_f)$ 为其有限位换基，则 $Ya$ 生成该正交补的整格。 [Lean 源码 · 选择两个互补子空间的有理基与有限位本原列](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=36#L27)

正交补的判别式也为 $d$。为此，对搬到整坐标后的两组互补列使用 Jacobi 判别式等式，环境 Gram 矩阵取单位矩阵。两组列正交，因为 $u$ 是酉的。其中用于修正的相对指数为一，因为第一组列在整坐标下本原，参数块取空。因此两个 Gram 行列式的广义指数相同，开平方得到所述等式。 [引用引理 · 幺模格的互补判别式](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FLatticeComplement.lean#l76-fillingjacobi_perp_discriminant) · [Lean 源码 · 在本原正交补情形应用等式](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=40#L36)

在每个无穷位 $v$ 取可逆矩阵 $r_v$，使 $Y_vr_v$ 的列正交归一。于是 $|\det r_v|^2=\det(Y_v^*Y_v)^{-1}$。用无穷位矩阵 $r_v$ 和有限位矩阵 $a$ 组成 $A\in\mathrm{GL}_s(\mathbb A_E)$。复位的行列式因子取模平方，有限位因子为 $[\det a]^{-1}$，故

$$
|\det A|_{\mathbb A_E}
=\left(\prod_v\det(Y_v^*Y_v)\,[\det a]\right)^{-1}=d^{-1}.
$$

[Lean 源码 · 无穷位等距化与行列式范数](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=60#L41)

对 $A$ 用 Minkowski 第二定理，得到 $E^s$ 的一组基 $b_i$ 和整数 $m_i$。在有限位 $a^{-1}b_i$ 整，所以 $X_i=Y b_i$ 在 $L$ 中。在无穷位 $\|Y_v b_i\|=\|r_v^{-1}b_i\|$，所以所有无穷位合起来的 Euclidean 范数 $\|X_i\|$ 至多 $2^{m_i}$。这些列独立并张成 $V^\perp$，因而共同正交补就是 $V$。Minkowski 的行列式界给出

$$
(\prod_i\|X_i\|)^{2f}
\le 2^{2f\sum_i m_i}
\le (8fs\,\mathrm{rd}_E)^{fs}\,d .
$$

空基的行列式与乘积按 $1$ 计。 [数学证明 · 阿代尔版 Minkowski 第二定理](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FMinkowskiSecond.lean#l161-minkowski_second) · [Lean 源码 · 整向量、核与范数乘积的结论](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=60#L42)

[Lean 源码](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=60#L27)

### L65 Filling.tsum_sublatticeDisc_inv_le

沿用格 $L$，对每个余维 $s$ 的子空间 $V$ 取上一条的一组有序整向量 $(X_1,\dots,X_s)$。共同正交补恢复 $V$，故这个选择给出从子空间到向量组的单射。将 Siegel 的乘积上界取 $k+1$ 次幂并整理，得到

$$
\operatorname{disc}(L\cap V)^{-(k+1)}
\le (8fs\,\mathrm{rd}_E)^{fs(k+1)}
\prod_{i=1}^s\|X_i\|^{-2f(k+1)} .
$$

[Lean 源码 · 把子空间的权放到给定整向量组的纤维中](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=83#L73)

在实维数 $2fk$ 的标准无穷位空间中，非零格点的范数至少为一，两不同格点的距离也至少为一，因为差仍是非零格点。指数 $2f(k+1)$ 至少比维数大二。分离点的倒幂和引理给出

$$
\sum_{X\in L\setminus\{0\}}\|X\|^{-2f(k+1)}\le 5^{2f(k+1)}.
$$

把向量组的和扩大到所有非零格点的 $s$ 元组。各项非负，按 $s$ 个坐标分别求和，再合并上面两个估计，得到上界 $(200fs\,\mathrm{rd}_E)^{fs(k+1)}$。若 $s\le k$，把底数中的 $s$ 换成 $k$，即得引理所述的 $(200fk\,\mathrm{rd}_E)^{fs(k+1)}$。当 $s=0$，按空积取一。若 $s>k$，没有所求的子空间，原和为零。 [引用引理 · 分离格点的倒幂和](/proof/notes?file=src%2FLib%2FAdelic%2FQuotientMeasure%2FPacking.lean#l141-tsum_inv_pow_le_of_separated) · [Lean 源码 · 把多元权的和界为单元和的乘积](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=83#L69)

[Lean 源码](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=83#L65)

## 幺幂群的强逼近和类层的自由性

### L89 有限阿代尔中有迹为一的元素

有理数 $1/2$ 的有限阿代尔像被共轭固定，因此它与其共轭的和为一。 [Lean 源码 · 迹一结构](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=89#L87)

### L94 besselU_dense

有理幺幂群在有限阿代尔幺幂群中稠密。按旗层分解一个有限位幺幂元。中间层及其后的单层幺幂交为平凡群，其余单层元素可写成 Heisenberg 元，参数是若干自由坐标及一个反自伴坐标。每个自由坐标可以由 $E$ 逼近，因为 $E$ 在 $\mathbb A_f$ 稠密。反自伴坐标也可逼近，因为连续映射 $a\mapsto a-\bar a$ 满射到反自伴子空间，对反自伴 $z$ 可取 $a=z/2$。 [引用引理 · 有理域在有限阿代尔中稠密](/proof/notes?file=src%2FLib%2FAdelic%2FAdeles%2FAdeleTopology.lean#l134-denserange_algebramap_finadele) · [Lean 源码 · 按旗层归纳并逼近单层参数](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=106#L94)

Heisenberg 元的矩阵项是参数的连续函数，而且用有理参数构造再嵌入与直接在有限阿代尔中构造一致。因此每个单层元素都在有理幺幂像的闭包中。闭包是子群，含有这些单层元素的乘积，于是包含全部有限位幺幂群。 [Lean 源码 · 验证 Heisenberg 构造与系数环的嵌入相容](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=110#L102)

[Lean 源码](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=110#L94)

### L120 Filling.unipotentChar_one

单位矩阵的简单根和为零，加法特征在零处取一，所以 $\mathrm{unipotentChar}(1)=1$。 [Lean 源码 · 单位元上的字符值](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=121#L120)

### L125 Filling.exists_besselU_approx

设 $x$ 属于有限位幺幂群，$y$ 属于有限位酉群。$x yK(g)y^{-1}$ 是含 $x$ 的开邻域，因为主层由可逆矩阵整性与除以 $g$ 后的差项整性定义，两条件都开。有限格基换基保持幺幂子群，故强逼近给出有理 $u\in\mathcal U(E)$，使其有限位像落在该邻域，等价于 $y^{-1}x^{-1}u_{\mathrm{fin}}y\in K(g)$。 [Lean 源码 · 对由主层给出的开邻域应用强逼近](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=131#L123)

### L135 Filling.unipotentChar_eq_of_mem_principalLevel

设 $u,v$ 属于有限位幺幂群，$h$ 属于中间酉群 $\mathcal H$，且 $u^{-1}h^{-1}vh\in K(g)$。简单根和在幺幂元乘法下可加。$h$ 固定框架，所以共轭不改 $v$ 的简单根和。于是差元的简单根和为 $\sigma(v)-\sigma(u)$。主同余条件给出 $(\sigma(v)-\sigma(u))/g\in\widehat{\mathcal O}$。自对偶特征在该整环上取一，因此 $u,v$ 的幺幂字符值相同。 [引用引理 · 主层上的简单根和被模数整除](/proof/notes?file=src%2FLib%2FAdelic%2FPoincare%2FBesselSubgroup.lean#l57-inv_mul_simplerootsum_mem) · [Lean 源码 · 对简单根和之差应用自对偶特征](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=141#L133)

### L145 Filling.eq_and_mem_classUnip_of_besselS

设 $\gamma\in\mathcal S(E)$，且 $h_c^{-1}\gamma_{\mathrm{fin}}h_d\in K(g)$。分解 $\gamma=u\iota(\eta)$，其中 $u\in\mathcal U(E)$、$\eta\in U(X_0)(E^+)$。有限位相对位置分解的第一因子仍在 $\mathcal U$，第二因子是 $h_c^{-1}\iota(\eta_{\mathrm{fin}})h_d\in\mathcal H$。若两因子的乘积属于主层，则第二因子也属于主层。原因是在格基中 $\mathcal H$ 因子的矩阵项及逆矩阵项，要么取自原乘积与其逆，要么取自单位矩阵，故保持整性与主同余。 [引用引理 · 从幺幂乘积中取出中间酉群的主层条件](/proof/notes?file=src%2FLib%2FAdelic%2FPoincare%2FBesselSubgroup.lean#l65-besselh_apply_eq_or "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 对相对位置分解](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=150#L143)

由列层是主层原像，两个列代表因此属于同一双陪集，即 $c=d$。在这个双陪集代表处，列层自同构群平凡，故 $\eta=1$。于是 $\gamma=u$，再用原相对位置的主同余条件得到 $\gamma\in\mathcal U_c(g)$。 [引用引理 · 双陪集代表及其平凡稳定子](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FPartialDerivComm.lean#l128-eq_and_eq_one_of_doublecoset_rep) · [Lean 源码 · 得出同类且有理元属于类幺幂层](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=150#L145)

### L152 Filling.exists_rat_approx_unipotentChar_eq

给定有限位幺幂元 $u$，$h_c u h_c^{-1}$ 仍幺幂。用强逼近取有理 $u_0$，使 $h_c^{-1}(h_c u^{-1} h_c^{-1})(u_0)_{\mathrm{fin}}h_c\in K(g)$，也就是 $u^{-1}\mathrm{termPosition}(c,c,u_0)\in K(g)$。由字符相容引理，$u$ 和 $(u_0)_{\mathrm{fin}}$ 的字符值相同。 [Lean 源码 · 共轭后逼近并恢复字符值](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=156#L152)

### L158 Filling.exists_besselS_mem_termsOver

设 $s$ 属于 $\mathcal S$ 的有限约化像，取 $k\in K\cap\mathcal S$ 约化为 $s$。固定左类 $c$，写 $h_c k=u\iota(v)$，其中 $u$ 有限位幺幂，$v\in U(X_0)(\mathbb A_f)$。将 $v$ 写成 $\eta_{\mathrm{fin}}r_d a$，其中 $\eta$ 有理、$r_d$ 是右类代表、$a$ 属于列层。强逼近给出有理幺幂元 $x$，使

$$
\ell=\iota(v)^{-1}u^{-1}x_{\mathrm{fin}}\iota(v)\in K(g).
$$

[Lean 源码 · 分解有限位 Bessel 元并选有理幺幂逼近](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=163#L158)

取 $\gamma=x\iota(\eta)$。由这些分解，其相对位置为 $k\ell\iota(a)^{-1}$。因为 $\ell$ 与 $\iota(a)$ 都在主层，这个相对位置仍整且约化为 $s$。所以 $\gamma$ 是所求右类 $d$ 上的有理 Bessel 项。 [Lean 源码 · 验证新的相对位置有指定约化](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=165#L164)

[Lean 源码](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=165#L158)

### L170 Filling.eq_one_of_reduceAt_eq_one

设标准正定酉群的秩为 $m\le k$。第 $i$ 个辅助素数上所选位点互异，共 $f$ 个且范数均为 $q_i$。已知 $f\ge k\ge 1000(2o+2)$，故有至少两个无穷位。又因 $m\le k\le b$、$b\ge1000$、$q_i\ge b^{10}$，

$$
(2m)^{[E:\mathbb Q]}=(2m)^{2f}\le(4b^2)^f<q_i^f .
$$

因此这组选定位点满足正定酉群的自由层引理。题设中的有限位共轭整矩阵约化为一，故其有理元给出一个该层类代表的自同构，必须为一。有限位嵌入单射，原有理元亦为一。 [引用引理 · 所选位点的范数积足够大则类稳定子平凡](/proof/notes?file=src%2FLib%2FShimura%2FIntegralModel%2FNeatLevel.lean#l328-classaut_eq_bot) · [Lean 源码 · 验证秩与素数的数值条件](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=176#L167)

## 框架配对与判别量

### L187 Filling.frameImage_mul

取矩阵的框架列等于右乘列矩阵 $F$，所以 $(ss')F=s(s'F)$。 [Lean 源码 · 框架像与乘法相容](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=187#L187)

### L189 Filling.frameImage_mul_of_mem_besselU0

若 $u\in\mathcal U_0$，则 $uF=F$。由上一条 $(\gamma u)F=\gamma F$。 [Lean 源码 · 右乘框架固定子群保持框架像](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=190#L189)

### L192 Filling.frameImage_inv_mul_eq_iff

因为 $s$ 可逆，$s^{-1}s'F=F$ 当且仅当 $s'F=sF$。 [Lean 源码 · 左乘可逆矩阵消去逆元](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=193#L192)

### L201 Filling.star_mul_last_eq_of_frameImage_eq

若 $Fx=\gamma Fy$，对两侧取 Hermitian 自配对。$\gamma$ 是酉的，框架自身的 Gram 矩阵除 $z$ 方向的 $-N$ 外全为零。于是 $-N\bar x_o x_o=-N\bar y_o y_o$。消去 $-N\ne0$ 得结论。 [Lean 源码 · 比较共有向量两种表达式的自配对](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=203#L201)

### L205 Filling.frameProducts_mulVec_of_frameImage_eq

对 $Fx=\gamma Fy$ 左乘 $F^*J$，右边变为 $Z(\gamma)y$，左边只有末项 $-N x_o$。 [Lean 源码 · 与全部框架向量配对](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=207#L205)

### L209 Filling.eq_zero_of_ratMiddle_form_eq_zero

若中间向量的 $z$ 坐标为零，自配对只有 $X_0$ 的正定部分。经任一无穷位嵌入后，它等于各坐标模平方之和。若原自配对为零，则每个坐标的像为零，嵌入单射给出原向量为零。 [Lean 源码 · 在一个无穷位使用正定平方和](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=210#L209)

### L215 Filling.norm_sq_middle_part_eq

设 $t=\gamma Fy$，$Z(\gamma)y$ 只有末项 $D$。这表示 $t$ 与所有 $e_a$ 正交，且 $h(z,t)=D$。因此 $t$ 的对偶双曲坐标全为零，$z$ 坐标为 $-D/N$。由 $\gamma$ 的酉性，有 $h(t,t)=h(Fy,Fy)=-N\bar y_o y_o$。令 $t_0$ 为 $X_0$ 分量，在每个 $v$ 写出该等式并乘 $N$，得到

$$
N\|\Phi_v(t_0)\|^2=|\Phi_v(D)|^2-N^2|\Phi_v(y_o)|^2 .
$$

若右边在某处至多为零，则左边的各非负平方都为零，从而 $t_0=0$，$t$ 在框架跨度内。 [Lean 源码 · 先确定对偶双曲与末坐标，再比较自配对](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=223#L212)

### L225 Filling.map_termDisc_eq_norm

从伴随矩阵取 $y=\operatorname{adj}(Z(\gamma))\mathbf e_o$。这样 $Z(\gamma)y=D_{o+1}\mathbf e_o$，且 $y_o=D_o$。上一条给出

$$
\Phi_v(\mathfrak g(\gamma))
=|\Phi_v(D_{o+1})|^2-N^2|\Phi_v(D_o)|^2
=N\|\Phi_v(t_0)\|^2\ge0 .
$$

所以该像是非负实数，等于其复数范数。这个论证允许 $Z(\gamma)$ 奇异，因为伴随矩阵恒等式不要求可逆。 [引用引理 · 伴随矩阵的末列](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FEichlerMaps.lean#l51-exists_mulvec_eq_single_det) · [Lean 源码 · 把判别量写成非负平方和](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=228#L225)

### L230 Filling.hasLevel_last

若 $\mathfrak g(\gamma)\ne0$，那么 $D_{o+1}\ne0$。确实，若 $D_{o+1}=0$，判别量在任一无穷位既是 $-N^2|\Phi_v(D_o)|^2\le0$，又按上一条非负，只能为零，违背嵌入的单射性。层 $j=o+1$ 的正常形条件没有待检验的框架指标，取单位系数即可。其余两个层条件由 $D_{o+1}\ne0$ 与给定的判别量条件成立。 [Lean 源码 · 非零判别量给出最高层](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=231#L230)

### L233 Filling.gramDiscReal_realFrameGram_ratToInf

令 $P_v=\prod_{a=0}^o s_{v,a}^2$。换基后满框架子式为 $P_v\Phi_v(D_{o+1})$。由于 $s_{v,o}^2=1/N$，前 $o$ 阶子式变成 $NP_v\Phi_v(D_o)$。规范化形式的末坐标为 $-1$，其判别量等于两个新子式模平方之差，即 $P_v^2\Phi_v(\mathfrak g(\gamma))$。根据非负性，取实部后得 $P_v^2|\Phi_v(\mathfrak g(\gamma))|$。 [数学证明 · 框架主子式的无穷位缩放](/proof/notes?file=src%2FNew%2FFilling%2FSetup.lean#l379-fillingdet_submatrix_realframegram_rattoinf) · [Lean 源码 · 代入两种子式并取实部](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=236#L233)

## 框架、相对位置与近项的界

### L238 Filling.ratToInf_mem_besselU0

$u\in\mathcal U_0$ 同时满足幺幂的矩阵形状与逐个固定框架的条件。逐项嵌入并以非零对角矩阵换基保留零项、对角的一和固定的框架列。因此 $u$ 在每个无穷位的像仍在 $\mathcal U_0$。 [Lean 源码 · 两个逐项条件都在无穷位保持](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=239#L238)

### L241 Filling.mul_mem_boxedPoints_iff

若每个 $u_v$ 都在 $\mathcal U_0$，则 $(u_vy_v)^{-1}F=y_v^{-1}u_v^{-1}F=y_v^{-1}F$，框架盒的条件不变。Bessel 大小在 $\mathcal S$ 左乘下也不变，因此截断条件不变。 [Lean 源码 · 框架和 Bessel 大小同时保持](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=243#L241)

### L245 IsNormalForm.ratToInf

有理正常形对每个 $a\ge j$ 给出共有向量 $Fx=\gamma Fy$，两侧系数在 $a$ 处分别为 $c,1$，且高于 $a$ 的系数为零。对该等式施加 $\Phi_v$ 后左乘 $s_{v,a}D_v^{-1}$。两边的框架系数都按 $s_{v,a}/s_{v,b}$ 缩放，因此高位零项保持，在 $a$ 处留下 $\Phi_v(c),1$。而 $\Phi_v(c)\overline{\Phi_v(c)}=1$，所以无穷位像满足同一正常形。 [Lean 源码 · 换基保留共有向量的高位与首项系数](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=250#L245)

### L252 Filling.termsOver.isIntMatrix_termPosition

项集的条件给出一个整格稳定子中的矩阵，等于该项的相对位置。从整格稳定子的定义即得相对位置矩阵逐项整。 [Lean 源码 · 从项集成员条件取出整见证](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=253#L252)

### L255 Filling.classCoord_conj_splitGram

类格的基矩阵 $B_c$ 由标准格基矩阵左乘中间酉群的代表得到。因代表保持 $J$，有 $B_c^*JB_c=J_{\mathrm{lat}}$。记 $C_c=B_c^{-1}$，左右乘以对应的逆矩阵，得 $C_c^*J_{\mathrm{lat}}C_c=J$。 [Lean 源码 · 对类格基的 Gram 等式取逆换基](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=257#L255)

### L259 Filling.frameImage_termPosition

有限位相对位置写成 $C_c\gamma_f B_{c'}$。两种类格基只改变中间的 $X_0$ 基列，都固定框架 $F$。所以相对位置的框架像为 $C_c\gamma_f F$。 [Lean 源码 · 右类的格基变换固定框架列](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=260#L259)

### L262 Filling.frameGram_termPosition

因为 $C_cF=F$，相对位置框架像 $C_c\gamma_f F$ 与标准框架的格基配对等于 $(C_cF)^*J_{\mathrm{lat}}C_c\gamma_f F$。把中间三个因子并为 $C_c^*J_{\mathrm{lat}}C_c=J$，得到有限位嵌入的 $Z(\gamma)$。 [Lean 源码 · 将有限格基配对还原到有理配对](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=266#L262)

### L268 Filling.IsNear.mul_of_mem_besselU0

若 $y$ 见证 $\gamma$ 为近项，取 $u_\infty y$ 作为 $u\gamma u'$ 的见证。它被 $(u\gamma u')_\infty^{-1}$ 左移后等于 $(u')_\infty^{-1}\gamma_\infty^{-1}y$。由于 $u,u'$ 都逐个固定框架，上述两次左乘均保持框架盒与截断条件。 [Lean 源码 · 变换近项的见证点](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=270#L268)

### L278 Filling.mem_besselS_iff_frameImage

对层 $o+1$ 应用旗三角性刻画。需要检查单位矩阵条件的列正是 $e_a$ 与 $z$ 这些框架列。在第 $a$ 个这样的列中，行的旗层若不低于 $a$，矩阵项必须与单位矩阵一致。这等价于 $s f_a-f_a$ 落在所有较早框架向量的跨度。 [引用引理 · 旗三角性逐项刻画](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FBruhat%2FFloorGroups.lean#l96-mem_unitrigroup) · [Lean 源码 · 应用于 Bessel 子群的框架列](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=279#L275)

### L281 Filling.pow_le_tailScale

因 $k\ge1000(2n)^9$，有 $kf/4\ge128000 n^9 f\ge 10^5 n^9f$。对 $e\le10^5n^9 f$，以 $b\ge1000$ 为底比较幂，得到 $b^e\le b^{kf/4}=\tau$。 [Lean 源码 · 比较尾部尺度的指数](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=283#L281)

### L285 Filling.tailScale_pow_four

因为 $b>0$，实幂的幂次法则给出 $(b^{kf/4})^4=b^{kf}$。 [Lean 源码 · 尾部尺度四次幂](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=286#L285)

### L288 Filling.of_size_bounds

两个辅助素数都至少为二，所以 $g\ge2$。取 $e=1$ 用前面的幂比较得 $\tau\ge b\ge1000$。两个能量非负，因为列维数及有限约化阶非负，且 Bessel 度和质量严格为正。$N$ 为正素数，幺幂共体积已证明为正，$b$ 的所需下界都来自 $b\ge1000$。有限约化子群含单位元，所以其基数也严格为正。各条件都成立，可以把它们同时交给所给的蕴含。 [Lean 源码 · 收集后续估计的正性和大小假设](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=293#L288)

### L295 Filling.IsNear.norm_frameProducts_le

取近项见证 $y$。在 $v$ 处，规范化配对是 $y_v^{-1}F$ 的一列与 $y_v^{-1}\gamma_{\infty,v}F$ 的一列的 Hermitian 配对。$J_1$ 的算子范数为一，两列的范数由框架盒都界为 $b^{2n^2}$，故配对模至多 $b^{4n^2}$。要还原 $\Phi_v(Z(\gamma)_{ab})$，除以尺度 $s_{v,a}s_{v,b}$。其绝对值至少为 $1/N$。因此有理配对的像绝对值至多 $Nb^{4n^2}\le b^{5n^2}$，最后用 $N\le b^{60n}$ 与 $n\ge60$。 [引用引理 · 两个框架向量的范数控制配对](/proof/notes?file=src%2FNew%2FRealPlace%2FFrameNorm.lean#l92-norm_realframegram_le_mul) · [Lean 源码 · 还原缩放并比较幂次](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=300#L295)

### L302 Filling.IsNear.norm_map_leadingMinor_le

对 $j$ 阶前导主子式将行列式按置换展开。上一条给出每个乘积至多 $b^{5n^2j}$，共有 $j!$ 项。由 $j\le n\le b$ 得 $j!\le b^j$，所以子式的模平方至多 $b^{10n^2j+2j}\le b^{11n^3}$。 [Lean 源码 · 用矩阵项的界控制行列式的平方](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=305#L302)

### L309 Filling.termsOver.eq_and_mem_classUnip₀

设 $\gamma,u$ 具有同一左类与同一剩余矩阵，且 $\gamma F=uF$。差元 $\eta=\gamma^{-1}u$ 固定 $F$，故由框架刻画 $\eta\in\mathcal S(E)$。其相对位置是两个原相对位置的商，在有限位属于主层，因为两者约化相同。由列层自由性，右类必须相等。记共同的右类为 $d$，则 $\eta$ 在 $\mathcal U_d(g)$ 中，又因为它固定框架，故在 $\mathcal U_d^0(g)$ 中。 [Lean 源码 · 对差元使用 Bessel 子群的类判别，再取固定框架部分](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=313#L309)

### L315 Filling.isIntegral_frameProducts

对一个项，有限位相对位置矩阵整，格基 Gram 矩阵也整，因此其框架内积的每一项在 $\widehat{\mathcal O}$。有限位换基配对公式把这些项认作有理框架内积的有限阿代尔像。用 $E\cap\widehat{\mathcal O}=\mathcal O_E$，得每个有理框架内积都是代数整数。 [框架配对公式](#l262-fillingframegram_termposition) · [Lean 源码 · 从有限位整性推出全局代数整性](/?file=src%2FNew%2FFilling%2FNearTerms.lean&view=source&end=317#L315)
