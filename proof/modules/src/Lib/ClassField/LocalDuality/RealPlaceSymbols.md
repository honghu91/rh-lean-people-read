# 局部不变量、余循环的基数与实处

### L28 IsLocalGalois.mem_zmultiples_of_resH2_eq_zero

先证素指数情形。若 $p=[\Gamma:V]$ 是素数且 $V$ 正规，商为循环群，故取 $\ker\psi=V$ 的连续特征 $\psi$。由 `cyclicClass_spec`，被 $V$ 分裂的类恰是 $(\psi,y)$，其中 $y\in k^\times$；由 `cyclicClass_eq_zero_iff_norm`，这个符号在 $K=\Omega^V$ 的范数群 $N$ 上为零。令 $c=|\mathcal O_k/p\mathcal O_k|$，$q(Y)=|\operatorname{coker}(p:Y\to Y)|/|\ker(p:Y\to Y)|$，这里乘法群按加法记号计。由 `cokerKerIndex_local_units` 及 `IsLocalGalois.of_finite` 的整环商计数，
$$
q(k^\times)=pc,\qquad q(K^\times)=pc^p.
$$
`tate_index_formula_norm` 给出 $[k^\times:N]^{p-1}q(K^\times)=q(k^\times)^p$；因 $c>0$、$p-1>0$，解得 $[k^\times:N]=p$。$\beta$ 非零，否则 $1$ 杀掉 $\beta$ 而 $p$ 不整除 $1$。于是代表 $\beta$ 的元素在 $k^\times/N$ 中非单位元，生成这个素数阶群；取整数幂再应用符号映射即得 $x$ 是 $\beta$ 的整数倍。

一般情形取 $S=\mathbb Z\beta$，对 $x$ 用 `mem_of_prime_step`。所需一步如下：设 $V\le W\le U\le\Gamma$，$W$ 在 $U$ 中正规且指数为素数，并有 $s\in S$ 使得 $x-s$ 限制到 $W$ 为零。令 $d=[W:V]$，$\beta'=d\,\operatorname{res}_U\beta$。因为 $\beta$ 在 $V$ 上为零，`index_smul_eq_zero_of_resH2` 说明 $\beta'$ 在 $W$ 上为零。若 $n\beta'=0$，同一引理对 $U$ 给出 $nd[\Gamma:U]\beta=0$，故 $[\Gamma:V]=[\Gamma:U][U:W]d$ 整除 $nd[\Gamma:U]$。消去正因子得 $[U:W]\mid n$。由有限扩张定理 $\Omega^U$ 仍具 `IsLocalGalois` 结构，在它上应用素指数情形，得到 $\operatorname{res}_U(x-s)=j\beta'$。取 $s'=s+jd\beta$，则 $s'\in S$ 且 $x-s'$ 在 $U$ 上为零，完成素指数推进，故 $x\in S$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=50#L28)

### L55 IsLocalGalois.isClassOfInv_classOfInv

取阶为 $1$ 的一致化元 $\pi$ 和算术 Frobenius $\phi_0$。由 `existsUnique_unramified_char`，对每个 $r\in\mathbb Q/\mathbb Z$ 有唯一不分歧特征 $\chi_r$，满足 $\chi_r(\phi_0)=r$。唯一性使 $r\mapsto\chi_r$ 可加。候选映射取 $c(r)=(\chi_r,\pi)$。

先证明整除关系。对不分歧特征 $\chi$，若 $(\chi,w)=0$，由 `cyclicClass_spec`，$w$ 是 $\ker\chi$ 固定域中的一个元素 $y$ 的范数。因惯性群包含于 $\ker\chi$，由 `exists_ordRat_eq_intCast`，$y$ 的归一化阶为某个整数 $j$。范数的各个共轭因子有同一阶，因为 $\Gamma$ 保持赋值。因此 $\operatorname{ord}_k(w)=[\Gamma:\ker\chi]\,j$。特别地，若 $c(r)=0$，用 $\operatorname{ord}(\pi)=1$，得 $[\Gamma:\ker\chi_r]\mid1$，所以 $\chi_r=0$ 且 $r=0$，$c$ 单射。

现设 $\operatorname{ord}_k(w)=n$。$(\chi,\pi)$ 与 $(\chi,w)$ 都被 $\ker\chi$ 分裂，且若一个自然数倍杀掉 $(\chi,\pi)$，由刚证的整除关系，该倍数能被 $[\Gamma:\ker\chi]$ 整除。由 `mem_zmultiples_of_resH2_eq_zero`，$(\chi,w)=j(\chi,\pi)$。将整除关系应用于阶为 $j-n$、符号为零的 $\pi^j/w$，得到 $[\Gamma:\ker\chi]\mid (j-n)$。该指数杀掉一切被 $\ker\chi$ 分裂的类，所以 $j(\chi,\pi)=n(\chi,\pi)$。若 $\phi$ 是任意算术 Frobenius，则 $\phi^{-1}\phi_0$ 在惯性群中，故 $\chi(\phi)=\chi(\phi_0)$，由唯一性 $\chi=\chi_{\chi(\phi)}$。于是 $(\chi,w)=n c(\chi(\phi))$。候选映射满足全部条件，用选择性质得到 `classOfInv` 的所需性质。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=72#L55)

### L77 IsLocalGalois.pairMapH2_classOfInv

取两侧的算术 Frobenius $s,t$。在 $\Gamma$ 上取不分歧特征 $\chi$ 使 $\chi(s)=r$。由 $w$ 阶为 $1$，`isClassOfInv_classOfInv` 写出 $c_k(r)=(\chi,w)$。沿 $(\phi,j)$ 逐项作用于余循环，其像为 $(\chi\circ\phi,j(w))$，因为 $j$ 等变并保整数幂。惯性元素沿 $\phi$ 进入惯性群，所以 $\chi\circ\phi$ 不分歧。由 `IsFrob.map`，$\phi(t)$ 在 $A$ 上是 $q'$-Frobenius，而 $s^f$ 也是，因 $q'=q^f$。两者的差属于惯性群，故 $(\chi\circ\phi)(t)=\chi(s^f)=fr$。又 $j(w)$ 在 $k'$ 中的阶为 $e$，所以再用不变量公式得到 $e\,c_{k'}(fr)=c_{k'}(efr)$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=88#L77)

### L93 resH2_classOfInv

由 `IsLocalGalois.of_finite`，$\Omega^V/k$ 有 $e,f$ 满足 $ef=[\Gamma:V]$，剩余域基数取 $f$ 次幂，归一化阶乘 $e$。取底域阶为 $1$ 的一致化元作为见证，沿 $V\hookrightarrow\Gamma$ 及 $\Omega$ 的恒等映射用 `pairMapH2_classOfInv`，得到限制公式。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=96#L93)

### L98 IsLocalGalois.resH2_classOfInv_eq_zero

由 `resH2_classOfInv`，限制类是 $c_{\Omega^V}([\Gamma:V]r)$。假设使参数为零，且 $c_{\Omega^V}$ 是加法同态，故限制为零。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=99#L98)

### L106 IsLocalGalois.classOfInv_bijective

单射性来自 `isClassOfInv_classOfInv`。证满射：任给连续二余循环 $a$，由紧群上的局部恒定性引理 `exists_openNormalSubgroup_apply_eq`，存在开正规子群 $W$，使 $a(g,h)=a(g,1)$ 对 $h\in W$ 成立。余循环关系给 $a(g,1)=g\,a(1,1)$（系数用加法记号），所以限制到 $W$ 后是常值一上链 $a(1,1)$ 的上边界。记 $d=[\Gamma:W]$，取 $r=1/d+\mathbb Z$。由限制公式，$c_k(r)$ 被 $W$ 分裂；因 $c_k$ 单射，杀掉 $c_k(r)$ 的自然数必被 $d$ 整除。用 `mem_zmultiples_of_resH2_eq_zero`，$[a]=j\,c_k(r)=c_k(jr)$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=111#L106)

### L115 IsLocalGalois.exists_resH2_classOfInv_eq

设 $d=[\Gamma:V]>0$。$\mathbb Q/\mathbb Z$ 上乘 $d$ 满射，而 $\Omega^V$ 的 `classOfInv` 也满射。因此对给定 $y$ 可取 $r$ 满足 $c_{\Omega^V}(dr)=y$。再由 `resH2_classOfInv` 认出这是底域 $c_k(r)$ 的限制。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=117#L115)

### L125 IsLocalGalois.card_kummer_cocycles

用 Hilbert 90，边界映射给出短正合列 $1\to k^\times\to\Omega^\times\to Z^1(\Gamma,\Omega^\times)\to1$。由 `cokerKerIndex_mul_of_exact`，乘 $n$ 的余核基数与核基数之比沿此正合列可乘。底域项由 `cokerKerIndex_local_units` 等于 $n|\mathcal O_k/n\mathcal O_k|$。代数闭性使 $\Omega^\times$ 的 $n$ 次幂映射满射，其核为 $n$ 个单位根；满射性也传给商 $Z^1$。若 $c$ 表示后者 $n$-挠部分的 `Nat.card`，得到
$$
\frac1n=n|\mathcal O_k/n\mathcal O_k|\cdot\frac1c.
$$
左边非零，故 $c>0$，从而该群有限。清去分母得 $c=n^2|\mathcal O_k/n\mathcal O_k|$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=136#L125)

### L141 IsLocalGalois.finite_Z1_local

设 $N=|M|>0$。Cartier 对偶 $\operatorname{Hom}(M,\Omega^\times)$ 有限，因为像落在 $\mu_N$；其作用连续，故由 `exists_openNormalSubgroup_apply_eq` 有开正规子群 $U$ 逐点固定它。每个 $f:M\to\Omega^\times$ 因而在 $U$ 上等变。于是对 $z\in Z^1(\Gamma,M)$，$f\circ z|_U\in Z^1(U,\Omega^\times)$ 且被 $N$ 杀掉，由 `card_kummer_cocycles`，可能的值只有有限多个。记录所有 $f$ 的这些限制，再记录 $z$ 在有限商 $\Gamma/U$ 一组选定代表上的值，共只有有限多种记录。若两个余循环记录相同，利用 `CommGroup.forall_apply_eq_apply_iff`，因为这些特征分离 $M$ 的点，它们在 $U$ 上相同。它们又在代表上一致，而每个群元素是代表右乘某 $u\in U$，余循环关系便给出它们处处一致。因此记录给出到有限集的单射。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=149#L141)

### L155 IsLocalArtin.exists_frob_of_isUniformiser

取算术 Frobenius $\phi$，设 $H$ 为惯性群在拓扑交换化中的像；惯性群紧，故 $H$ 闭。对任一杀掉 $H$ 的特征 $\chi$，不变量公式给 $(\chi,\pi)=c_k(\chi(\phi))$，因为一致化元阶为 $1$。Artin 公式则给 $c_k(\chi(F\pi))=-(\chi,\pi)$。由 $c_k$ 单射，$\chi(F\pi)=-\chi(\phi)$。因此 $[\phi^{-1}]/F\pi$ 在所有这类特征下为零，由 `mem_of_forall_abelianLift`，它是某个惯性元素 $i$ 的类。于是 $F\pi=[(i\phi)^{-1}]$，且 $i\phi$ 仍是算术 Frobenius。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=162#L155)

### L173 char_eq_zero_of_cyclicClass_eq_zero

对任意 $g$，设 $r=\chi(g)$、$d=[\Gamma:\ker\chi]$。因为 $g^d\in\ker\chi$，$dr=0$。由 `resH2_classOfInv_eq_zero`，$c_k(r)$ 被 $\ker\chi$ 分裂，所以由 `cyclicClass_spec`，它等于某个 $(\chi,w)$，$w\in k^\times$。假设使这个类为零；由 $c_k$ 单射得 $r=0$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=176#L173)

### L181 DiscreteModule.HoldsCorestrictions.pairingAnnihilator_le

取与 $Y$ 正交的全群余循环 $z$。先证其在 $U$ 上的限制 $z'$ 与 $Y'$ 正交。任取 $y\in Y'$，由 `HoldsCorestrictions`，取陪集函数模上的余循环 $F$，其 Shapiro 像为 $y$，且沿陪集求和的余循环在 $Y$ 中。用 $b$ 将 $z$ 与 $F$ 作杯积得到陪集函数系数的类 $\beta$。在单位陪集取值给 $\operatorname{Shapiro}(\beta)=z'\cup y$；逐陪集求和给 $z\cup\sum F=0$，因为 $b$ 可加且与作用等变，而 $z$ 消去 $Y$。

由 `exists_resH2_classOfInv_eq`，取底域不变量 $r$，使 $c_k(r)$ 的限制就是 $\operatorname{Shapiro}(\beta)$。`mapH2_sum_eq_index_smul` 说明 $\beta$ 的求和类是 $c_k([\,\Gamma:U\,]r)$。它为零，由 $c_k$ 的单射性知 $[\,\Gamma:U\,]r=0$，再用限制公式得 $z'\cup y=0$。于是 $z'\in X'$。由 $X$ 的转移条件，取 $z'$ 的一个 Shapiro 提升 $G$，其和在 $X$ 中。$G$ 减去 $z$ 的常值函数提升后在单位陪集的像为零，由 `shapiro_H1` 是上边界。沿陪集求和，得到 $[\Gamma:U]z$ 等于 $\sum G$ 减去一个上边界，因而属于 $X$。最后乘给定的整数 $i$，逐点用 $i[\Gamma:U]m=m$，得 $z\in X$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=194#L181)

### L202 card_mul_card_le_of_orthogonal

记 $O$ 为底域整数环，$M^\vee=\operatorname{Hom}(M,\Omega^\times)$，取素数 $\ell$ 并设 $|O/\ell O|=\ell^d$。假定有限模 $M$ 被 $\ell^r$ 消去且被子群 $Q$ 逐点固定，每个群元素 $g$ 的某个幂 $g^{\ell^i}$ 在 $Q$ 中。用 `DiscreteModule.devissage_induction`，先证平凡且被 $\ell$ 消去的模，再证结论沿短正合列传递。相关余循环群由 `finite_Z1_local` 有限。

平凡情形，取 $M$ 的 $\mathbb F_\ell$ 基。对偶余循环在各基向量上的值是被 $\ell$ 杀掉的 $\Omega^\times$ 值余循环，且这些坐标确定原余循环。由 `card_kummer_cocycles` 和 $|O/\ell O|=\ell^d$，每个坐标有 $\ell^{2+d}$ 种，故 $|Z^1(\Gamma,M^\vee)|\le |M|^{2+d}$。另一方面，若 $y\in Z^1(\Gamma,M)$ 被全部对偶余循环消去，则对每个线性泛函 $j:M\to\mathbb F_\ell$，$j\circ y$ 是加法特征。对任意 $x\in k^\times$ 取 $\ell$ 次根 $a$，将其 Kummer 余循环 $g(a)/a$ 通过 $j$ 拉回为对偶余循环。其杯积由 `kummer_cup_eq_neg_cyclicClass` 等于 $-(j\circ y,x)$，其中用 $\mathbb F_\ell\hookrightarrow\mathbb Q/\mathbb Z$ 把特征写入循环类。此积为零，L173 使 $j\circ y=0$。泛函分离 $M$ 的点，故 $y=0$。由 `card_pairingAnnihilator_mul_card` 及 $\operatorname{Br}(k)\simeq\mathbb Q/\mathbb Z$，$W$ 的消去子与 $W$ 的基数乘积等于对偶余循环群的基数，因为 $W$ 中与全部对偶余循环正交的部分为零。用 $X$ 包含于该消去子即得上界。

对短正合列 $0\to M_1\xrightarrow{\iota}M\xrightarrow{\pi}M_2\to0$，对偶列在 $M^\vee$ 处正合且 $\pi^\vee$ 单射：杀掉 $M_1$ 的同态恰由商 $M_2$ 因子化。原列和对偶列都在一余循环的中间项保持正合，因为逐点唯一的原像继承连续性和余循环关系。由杯积的自然性，$((\pi^\vee)^{-1}X,\,\pi W)$ 在 $M_2$ 上正交，$(\iota^\vee X,\,\iota^{-1}W)$ 在 $M_1$ 上正交。有限群的核像计数表明 $|X||W|$ 是这两对基数乘积的积。用归纳上界及 $|M|=|M_1||M_2|$，得 $|X||W|\le |M|^{2+d}$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=229#L202)

### L237 DiscreteModule.local_duality_card_dvd

先在 $U$ 上看 $X',W'$。它们正交且基数乘积最大，所有余循环群有限。用一边的完整消去子替换另一边，仍正交，所以原来的基数已等于完整消去子的基数。由包含关系，$X',W'$ 各自就是对方的消去子。

因 $\gcd(|M|,[\Gamma:U])=1$，存在整数 $i$ 使 $i[\Gamma:U]$ 在 $M$ 上作用为恒等；对偶上逐点评估也有相同恒等。分别在两侧应用 `HoldsCorestrictions.pairingAnnihilator_le`，得到 $W^\perp\le X$ 与 $X^\perp\le W$；交换杯积次序时由 `cupProduct_flip` 改变符号，零条件保持。

令 $C=Z^1(\Gamma,M)$，$K_0$ 为对偶侧的整个配对核。由 $W^\perp\le X$ 知 $K_0\le X$。用 `card_pairingAnnihilator_mul_card` 和 $\operatorname{Br}(k)\simeq\mathbb Q/\mathbb Z$，$|L^\perp||L|=|C|\,|K_0\cap L|$。因为 $K_0\cap L\le K_0\cap X$，这整除 $|C|\,|K_0\cap X|=|X^\perp||X|$。再由 $X^\perp\le W$，后者整除 $|W||X|$，即得。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=250#L237)

### L258 isTotallyPositive_of_isTotallyComplex

若有 $K'\to\mathbb R$ 的嵌入，复合 $\mathbb R\to\mathbb C$ 得一个像被复共轭逐点固定的复嵌入，与 $K'$ 全虚矛盾。因此没有实嵌入，$x$ 在每个实嵌入下为正的条件自动成立。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=259#L258)

### L261 isReal_comp_algebraMap

对任意 $x\in K$，$c$ 固定它在 $\Omega$ 中的像。由假设，$j$ 将该像送到被复共轭固定的复数。因此 $j|_K$ 是实嵌入，亦即 `ComplexEmbedding.IsReal`。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=262#L261)

### L265 exists_isComplexConj

把实处 $w$ 的嵌入延到 $j:\Omega\to\mathbb C$。因 $w$ 是实处，$j$ 与 $\overline j$ 在 $K$ 上同值。用 `exists_smul_emb_eq`，取 $c\in\Gamma$ 使 $j(cx)=\overline{j(x)}$，这就是 `IsComplexConj` 的见证。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=267#L265)

### L270 IsComplexConj.mul_self

取见证 $j$。对任意 $x$，$j(c^2x)=\overline{\overline{j(x)}}=j(x)$，由 $j$ 单射得 $c^2x=x$。Galois 作用忠实，故 $c^2=1$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=271#L270)

### L275 IsTotallyPositive.exists_resH2_cyclicClass_eq_zero

取 $y\in\Omega^\times$ 使 $y^2=x$。令 $U$ 为 $y$ 的稳定群与 $2\chi$ 的核的交。两子群开，所以 $U$ 开。任取复共轭元素 $c$ 及其见证 $j$。由 `isReal_comp_algebraMap`，$j|_K$ 是实嵌入，故 $j(y)^2=j(x)$ 为正实数。复数的平方为正实数时自身为实数：写成 $a+bi$，虚部 $2ab=0$，而 $a=0$ 会使平方非正。因此 $j(cy)=\overline{j(y)}=j(y)$，所以 $c$ 固定 $y$。又 $c^2=1$，故 $2\chi(c)=0$，从而 $c\in U$。在 $U$ 上，$y$ 固定且 $2\chi|_U=0$，由 `resH2_cyclicClass_eq_zero`（循环类对特征和固定单位双线性），$(\chi|_U,y^2)=(2\chi|_U,y)=0$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=281#L275)

### L283 IsComplexConj.false_of_isTotallyComplex

若 $c$ 是复共轭，取定义中的 $j$。由 `isReal_comp_algebraMap`，其在 $K$ 上限制为实嵌入，违反 $K$ 全虚的假设。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=284#L283)

### L287 IsComplexConj.cycCharMod_eq_neg_one

取见证 $j$ 与任意 $N$ 次单位根 $\zeta$。因为 $N>0$ 且 $j(\zeta)^N=1$，$|j(\zeta)|=1$，故 $\overline{j(\zeta)}=j(\zeta)^{-1}$。由 $j$ 单射得 $c\zeta=\zeta^{-1}$，也就是 $\zeta^{N-1}$。按 `cycCharMod_eq_iff`，这对应模 $N$ 的 $-1$，取单位的底层值即得所求等式。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=290#L287)

### L295 IsComplexConj.cycChar_eq_neg_one

由 `cycCharMod_prime_pow_eq`，$\ell$ 进圆分特征模 $\ell^m$ 的值等于模 $\ell^m$ 的圆分特征。由 `IsComplexConj.cycCharMod_eq_neg_one`，每个归约都是 $-1$。再用 `PadicInt.ext_of_toZModPow`，所有归约确定 $\ell$ 进整数，因此 $\ell$ 进单位也等于 $-1$。 [Lean 源码](/?file=src%2FLib%2FClassField%2FLocalDuality%2FRealPlaceSymbols.lean&view=source&end=297#L295)
