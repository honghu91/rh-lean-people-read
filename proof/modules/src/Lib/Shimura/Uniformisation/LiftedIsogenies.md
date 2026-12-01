# 复一致化、刚性和同源的提升

### L29 exists_torusModel

用 nonempty_uniformisation 取解析一致化 $u:V\to A(\mathbb C)$，其中 $V=\mathbb C^d$，核为满格。对整数环的整基，利用 $u$ 的普遍性质把各乘法唯一提升到 $V$ 上的复线性映射，再沿 CM 嵌入的实基延拓成实线性族 $G$。整基展开给出 $u(G(c)z)=c\,u(z)$。用 linear_ext 比较两侧在一致化后的作用，证明 $G$ 保持乘积。
 
对每个标准坐标向量的一半，选其给定扭点在 $V$ 中的提升 $l_j$。以 $2l_j$ 为生成数据，用 $G$ 定义从 $\operatorname{RealVectors}$ 到 $V$ 的实线性映射 $P$。若 $2y$ 为整数向量，把 $y$ 写成半基向量的整数环线性组合，则 $u(P(y))=e(\operatorname{frameTorsionClass}(1,y))$。设 $L$ 为 $u$ 的核。在 $V$ 模掉 $P$ 的有理向量像后，$L$ 的像对除以 $2$ 稳定。实际上，对 $\lambda\in L$，$u(\lambda/2)$ 是二扭点，由 exists_apply_eq_of_torsion 与 frameTorsionClass_surjective，可选出给出这一扭点的 $y$，并由 $e$ 单射知道 $2y$ 为整数向量。上式说明 $\lambda/2-P(y)\in L$。$L$ 的像是有限生成的 $\mathbb Z$ 模，若它非零，对除以 $2$ 稳定会由 isIntegral_of_smul_mem_submodule 迫使 $1/2$ 在 $\mathbb Z$ 上整。因此其像为零。有理像含 $L$，满格性使 $P$ 实线性满射，维数比较使其成为等价 $Q$。由 $G$ 的乘法性，$Q(cw)=G(c)Q(w)$。
 
任取有理向量 $y$，取正整数倍使其框架扭类为零。于是该倍数满足上述半基公式，故 $u(Qy)$ 是扭点。用 $e$ 的扭点判据和单射性，把 $y\mapsto u(Qy)$ 写成唯一的整数环线性扭类映射再复合 $e$。该扭类映射由有限阿代尔矩阵 $m$ 表示。由 Appell–Humbert 一致化取得极化、theta 坐标和正 Riemann 形式。记 $R$ 为该形式沿 $Q$ 的拉回，置 $M=\varepsilon m^\dagger m$，其中 $\varepsilon$ 是全级结构 Weil 配对中的整有限幺元。对两个有理向量清分母，把所得扭点代入配对。比较提升的交换子与 Weil 配对，得 $R$ 的实指数特征等于由 $\xi$ 和 $M$ 给出的有限阿代尔特征。 [扭类映射的有限阿代尔矩阵](/proof/notes?file=src%2FLib%2FShimura%2FUniformisation%2FModelAlongArc.lean#l18-exists_matrix_torsionclass_eq) · [提升交换子与 Weil 配对](/proof/notes?file=src%2FLib%2FShimura%2FThetaGroup%2FComplexComparison.lean#l55-lift_commutator_iff_weil_pairing)
 
由该特征等式，$R$ 在有理向量对上取有理值。对各坐标对用非退化迹配对得到 $E$ 上的矩阵 $\beta$。由 $E$ 在其有限阿代尔中的对角像的稠密性及特征的分离性，得到 $\beta$ 的有限阿代尔像恰为 $M$。同一个特征恒等式在有理向量上比较 $R$ 与 $\operatorname{polarisationForm}(D,\beta)$。由实稠密性延拓后，两形式之差的实指数恒为 $1$，再由实线性知其差为零。$R$ 非退化，因此 $\beta$ 可逆，进而 $M$ 以及 $m$ 可逆。取 $g=m^{-1}$，由 gram_inv_of_gram_eq 得所需框架等式。$e$ 的单射性使 $u(Qy)=0$ 当且仅当 $m$ 给出的扭类为零。有理像已含 $L$，故整个一致化核恰是 $g$ 的周期格，给定全级点也由同一个扭类公式恢复。
 
最后用 hasSignature_iff 把签名条件拉到 $V$。它给出非零向量 $Y=Q(X)$ 及线性泛函 $\lambda$，满足 $G(c)Y=\Phi_{v_0}(c)Y$，且 $G(\overline{D.\beta})z-\Phi_{v_0}(D.\beta)z=\lambda(z)Y$。在 $v_0$ 坐标取向量 $X_{v_0}$，以 $\lambda(Q(e_j))$ 乘 $i/\operatorname{Im}\Phi_{v_0}(D.\beta)$ 为列向量的各项，记为 $w_j$。在 $z=Y$ 代入签名等式，得 $w\cdot X_{v_0}=2$。于是 $\ell=X_{v_0}w^{\mathsf T}-I$ 是反射。再利用签名等式和 $D.\beta$ 在其他位为实的条件，得 $Q$ 将 $v_0$ 处的 $i\ell$ 及其他各处的 $i$ 送到 $V$ 上的复结构。合并框架、正 Riemann 形式、坐标及级点条件，得到 PeriodMap 和 TorusModel，其全级扭点映射就是 $e$ 的扭点映射。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLiftedIsogenies.lean&view=source&end=113#L29)

### L118 ThetaObject.IsRigid.eq_zero_of_pairing_eq_zero

先沿 $t$ 把对象换基到 $B$，并用群换基的点等价把 $y$ 写成该对象的截面 $z$。配对对所有基变换及测试点为零，故由 exists_isTranslationLift_iff，$z$ 有 theta 平移提升。刚性和射影嵌入允许应用 card_nsmul_eq_zero_of_lift，得到 $Nz=0$，其中 $N$ 是 theta 结构的有限群阶，且 $N$ 在 $B$ 中为单位。由于它在原特征 $\ell$ 的域中也为单位，$N$ 与 $\ell^m$ 互素。把这两个消去关系拉回到题设非平凡环 $C$，由互素性得 $z$ 在该点为零。用 section_eq_zero_of_torsion 消去 $z$，再用点等价得到 $y=0$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLiftedIsogenies.lean&view=source&end=131#L118)

### L137 ThetaObject.IsRigid.eq_of_hom

以类定律在零点处的等式和配对相容性，得到第一对象的 Picard 类等于第二对象沿 $j$ 的拉回。由刚性、级点相容性及数据的奇数阶条件，应用 pull_eq_of_picClass_eq，将类等式提升为两套线性系统的等式。基环作用相同给出同一个结构映射，级点与各自族映射的复合也相同。X.eq_of_list_eq 因而给出 $x_1=x_2$。最后对 $j$ 后接族映射与原族映射使用射影嵌入的外延性，两者底映射和拉回坐标系统一致，得到所求复合等式。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLiftedIsogenies.lean&view=source&end=147#L137)

### L157 类型类实例 L157

作为 $k$ 模，对偶数环是 $k\oplus k\epsilon$，即两个有限 $k$ 模的积，所以它是有限模。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLiftedIsogenies.lean&view=source#L157)

### L164 isLinear_and_pairing_eq_of_reduction

在模 $\epsilon$ 的测试对象上，经两侧群换基的点等价，$f$ 的作用就是乘 $a$。线丛是相应基变换的拉回，所以这一识别也比较这些点取出的 Picard 类。对任意整数环标量 $c$，$f$ 与乘 $c$ 的交换子约化为零。AgreeModEps.ringChar_smul_and_smul_eq_zero 使该交换子被 $p=\operatorname{char}k$ 杀掉。由于 $f$ 与乘 $c$ 都是加法映射，从源预合成乘 $p$ 得零。乘 $p$ 是有限平坦满射，可消去，故 $f$ 线性。若 $f(y)=0$，在每个模 $\epsilon$ 的测试对象上可得 $ay=0$，这正是所需的 AgreeModEps。
 
若 $x$ 是 $x_0$ 的拉回，通过乘 $p$ 的忠实平坦覆盖，用 pairing_eq_of_fpqc_cover 将配对等式化为第一输入先乘 $p$ 的情形。由类定律，这就把配对类整体乘以 $p$。绝对 Frobenius 的 Picard 类公式将该乘法写成拉回。Frobenius 在测试底上杀掉平方为零的 $\epsilon$，所以拉回经模 $\epsilon$ 的测试对象。用前一步比较这些点的 Picard 类，再展开配对的加法差分，即得乘 $p$ 后的配对等式。由覆盖下降得原等式。 [绝对 Frobenius 的 Picard 类公式](/proof/notes?file=src%2FLib%2FShimura%2FDeformation%2FDrinfeldLifting.lean#l134-picclass_pull_absfrobenius) · [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLiftedIsogenies.lean&view=source&end=187#L164)

### L192 exists_lift_of_kills_ker

由于 $a\ne0$，约化的 $f$ 是 $x_0$ 上乘 $a$ 的有限平坦满射。平方零约化保持底空间，故 $f$ 满射并有有限纤维。由群概形的准有限判据 finite_flat_of_quasiFinite，$f$ 为同源。要使 $F$ 通过该同源下降，只须验证它杀掉有限局部代数点上的核。 [通过同源映射分解](/proof/notes?file=src%2FLib%2FShimura%2FAbelianScheme%2FThetaFamily.lean#l30-exists_factor_through_isogeny)
 
用 exists_finite_kernel_ring 把 $\ker f$ 表示为 $\operatorname{Spec}S$，记其闭嵌入为 $\iota$。乘 $a$ 在核上诱导环自同态 $\gamma:S\to S$，零截面诱导 $o:S\to k[\epsilon]$，结构映射记为 $i$。由 L164，乘 $a$ 的核点模 $\epsilon$ 为零。以 $S/\epsilon S$ 为测试代数，再用 $\iota$ 的单射性质，得到对每个 $s$ 有 $\gamma(s)=i(o(s))+\epsilon d_s$。因 $\epsilon^2=0$ 且 $\gamma$ 为基代数同态，
$$\gamma^2(s)=i(o(s))+\epsilon\gamma(d_s)=i(o(s))+\epsilon i(o(d_s))=i(o(\gamma(s))).$$
故核上乘 $a^2$ 为零。这样任意有限局部代数上的核点都满足题设的另一个消去条件，从而被 $F$ 杀掉。下降引理给出加法态射 $\mu$ 满足 $\mu f=F$。约化后有 $\bar\mu[a]=[ca]$，消去满射 $[a]$ 得 $\bar\mu=[c]$。 [Lean 源码](/?file=src%2FLib%2FShimura%2FUniformisation%2FLiftedIsogenies.lean&view=source&end=217#L192)
