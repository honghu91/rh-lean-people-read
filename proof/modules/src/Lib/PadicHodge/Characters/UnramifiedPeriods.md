# 正幂零化、局部性质传递与非分歧周期

### L19 eval₂_eq_zero_of_pos_pow

设 $S,T$ 是与系数域 $K$ 中元素交换的环元素，且 $a_i\ne0$。令 $p(X)=\prod_i(X-a_i)$，假设 $p(T)=0$。设对每个 $m>0$ 有 $\prod_i(ST^m-\alpha_i a_i^m)=0$。目标是把这个等式推到 $m=0$。

令 $B=K[X]/(p)$，$u$ 为 $X$ 的类。因为 $p$ 首一，$B$ 有限维。其常数项非零，故 $X$ 与 $p$ 互素，$u$ 是单位。对第 $i$ 个因子，定义线性映射 $\lambda_i:B\to A$，将多项式类 $b$ 送到 $S\,b(T)-\alpha_i b(a_i)$。两个评价都消去 $p$，所以映射定义良好。按原顺序乘这些线性映射的值，得到张量积上的线性映射 $\Lambda$。写 $U=u\otimes\cdots\otimes u$，则 $\Lambda(U^m)=\prod_i(ST^m-\alpha_i a_i^m)$。

$U$ 是有限维代数中的单位，所以其幂满足某个常数项非零的多项式关系。若起初有的关系常数项为零，可约去最低次的 $U$ 幂得到所需形式。将 $\Lambda$ 应用于这条关系，所有正次幂的值都为零，只剩非零系数乘 $\Lambda(1)=0$，从而 $\prod_i(S-\alpha_i)=0$。这一论证只需 $S,T$ 与系数交换，张量因子取值时按给定顺序相乘。[Lean 源码 · 有限维张量代数与正幂关系](/?file=src%2FLib%2FPadicHodge%2FCharacters%2FUnramifiedPeriods.lean&view=source&end=38#L17)

### L43 local_clauses_of_retract

设开嵌入 $\phi$ 由代数闭包的自同构 $c$ 给出。取相应位点 $A'=c^{-1}A$，并设对某个单位元邻域 $S$ 中的 $g$ 有 $r'(g)P=Pr(\phi g)$，其中 $P'P=I$。共轭使惯性群、分解群与诱导位点的系数嵌入对应。利用 $\phi$ 为开嵌入，缩小邻域后，这个交织关系可在对应的局部表示中使用。

若 $\ell$ 在 $A$ 处为单位，且 $r'$ 在一更小惯性邻域上平凡，则在交织等式左乘 $P'$，得 $r$ 在相应邻域上平凡。同理，对 $s\in S$，由 $Q(r'(s))P=P Q(r(\phi s))$，可将 $r'$ 的零化多项式传给 $r$。[Lean 源码 · 惯性与多项式取消](/?file=src%2FLib%2FPadicHodge%2FCharacters%2FUnramifiedPeriods.lean&view=source&end=61#L40)

在 $\ell$ 上方，将诱导位点的嵌入沿 $c$ 与 $\phi$ 重写。局部周期模上的线性映射仍有左逆，且在共同的局部开群上交织。可容许性沿单射的传递把潜在晶性从 $r'$ 传给 $r$。对相容的 Weil 对，$P$ 也交织线性 Frobenius，故周期模上的单射性传递零化式。若另有 $PP'=I$，$P$ 给出基变换同构，Hodge–Tate 跳跃沿该同构及对应的系数嵌入保持。 [沿单射传递可容许性](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean#l107-isadmissibleof_jointly_injective) · [沿单射传递零化式](/proof/notes?file=src%2FLib%2FPadicHodge%2FCrystalline%2FRegularityFrobenius.lean#l175-iskilledbyof_jointly_injective) · [Lean 源码 · 局部周期、跳跃和 Frobenius](/?file=src%2FLib%2FPadicHodge%2FCharacters%2FUnramifiedPeriods.lean&view=source&end=76#L62)

[Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCharacters%2FUnramifiedPeriods.lean&view=source&end=76#L43)

### L81 local_clauses_twist

设 $r'=\nu\otimes r$，$\nu$ 是一维标量角色。远离 $\ell$ 时，若两表示都在某惯性邻域平凡，则在两个邻域的交上张量也平凡。若两者对全惯性群平凡，张量同样如此。在 $\ell$ 上方，晶性与潜在晶性都沿张量乘积的可容许性传递。这给出有限型与良好性两条结论。

若 $\nu$ 在给定系数嵌入下的唯一跳跃为 $u$，取非零的相应 Hodge–Tate 周期。与该周期作张量将 $r$ 的次数 $v$ 周期移到次数 $v+u$，且保持其重数。因此跳跃多重集逐项加 $u$。

对于固定 Weil 元，若 $\nu$ 的作用被 $X-c$ 零化，它的线性作用就是标量 $c$。张量的作用于是为 $c$ 乘 $r$ 的作用，因此在 $r$ 上有零化式 $Q(cX)$ 就在 $r'$ 上得到零化式 $Q(X)$。远离 $\ell$ 此为矩阵代换，在 $\ell$ 上方用周期模的双线性配对及线性 Frobenius 的张量公式作同一代换。[Lean 源码 · 张量传递](/?file=src%2FLib%2FPadicHodge%2FCharacters%2FUnramifiedPeriods.lean&view=source&end=99#L78)

### L112 Frobenius 与 Galois 在周期张量环上的作用

对 $A_{\inf}\otimes_{\mathbb Z_p}T$，在第一个因子用 $\mathrm{FrobGal}$ 已有的代数作用，在系数代数 $T$ 上用恒等。两因子作用通过张量积的代数同态复合，因而所得作用保持加法、乘法与单位元。[Lean 源码 · 实例](/?file=src%2FLib%2FPadicHodge%2FCharacters%2FUnramifiedPeriods.lean&view=source&end=114#L112)

### L119 exists_unramified_period

设 $T$ 为有限自由的 $\mathbb Z_p$ 代数，且 $(1-a)^e$ 被 $p$ 整除。令 $\alpha=1\otimes a$，$\varphi$ 为周期环上的 Frobenius。目标先构造单位 $y$ 使 $\alpha\varphi(y)=y$。

令 $L(x)=\alpha\varphi(x)-x$。$\varphi-1$ 在 $A_{\inf}$ 上满射，张量 $T$ 后仍满射。给定余项 $v$，先解 $(\varphi-1)x=v$，则 $v=L(x)+(1-\alpha)\varphi(x)$。因为 $L$ 与乘 $1-\alpha$ 交换，重复 $e$ 次得 $v=L(n)+(1-\alpha)^e w$。后项被 $p$ 整除，故 $L$ 模 $p$ 满射。环的 $p$ 进完备性以及 $L$ 与乘 $p$ 交换，使解可逐次提升，故 $L$ 满射。 [Frobenius 减恒等的满射性](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean#l209-ainfexists_frobend_sub_xi_pow_mul_eq)

取 $L(x)=1$，令 $y=1+(1-\alpha)x$。则 $L(1)=\alpha-1$、$L((1-\alpha)x)=1-\alpha$，故 $L(y)=0$。$1-\alpha$ 模 $p$ 幂零且环 $p$ 进完备，故属于 Jacobson 根基。因此 $y$ 是单位。[Lean 源码 · 逐次求解与单位解](/?file=src%2FLib%2FPadicHodge%2FCharacters%2FUnramifiedPeriods.lean&view=source&end=134#L116)

对 $m\in\mathrm{FrobGal}$，其作用与 $\varphi$ 交换且固定 $\alpha$，故 $m(y)$ 也满足同一方程。因此 $m(y)/y$ 由 $\varphi$ 固定。$A_{\inf}$ 中 Frobenius 的不动部分为 $\mathbb Z_p$。张量自由模 $T$ 保持这一核，故比值来自 $T$。 [Frobenius 在周期环上的不动点](/proof/notes?file=src%2FLib%2FPadicHodge%2FPeriodRings%2FThetaKernel.lean#l103-exists_algebramap_eq_of_frobenius_eq)

若 $(s,k)$ 为 Weil 对，$(k,s)$ 的合成作用在 Witt 剩余环上为恒等。因此上述属于 $T$ 的比值在剩余环中等于 $1$。该系数嵌入在张量后仍单射，且 $y$ 的剩余像仍可逆，故比值本身为 $1$。于是 $\varphi^k s(y)=y$。结合 $\alpha\varphi(y)=y$ 的迭代式，得到 $s(y)=\alpha^k y$。[Lean 源码 · Frobenius 不动点和 Weil 对](/?file=src%2FLib%2FPadicHodge%2FCharacters%2FUnramifiedPeriods.lean&view=source&end=147#L135)

[Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCharacters%2FUnramifiedPeriods.lean&view=source&end=147#L119)

### L154 isPotCrys_of_unramified_char

设连续标量角色 $\nu$ 在一个惯性邻域中平凡。取更小的局部开子群 $U$，使 $\nu$ 在其惯性群上平凡，且 $\|1-\nu(g)\|_p<1$ 对 $g\in U$ 成立。取该群的 Frobenius 元 $\phi$，记其对应的剩余次数为 $f$。在代数闭系数域中取 $a^f=\nu(\phi)$，并要求 $\|1-a\|_p<1$。这样的根存在，因为 $X^f-\nu(\phi)$ 在 $1$ 处的值范数小于 $1$，其线性因子在 $1$ 的值之积也小于 $1$，至少一个因子范数小于 $1$。取含 $a$ 的有限系数整环 $O$，则 $(1-a)^e$ 对充分大的 $e$ 被 $p$ 整除，可用 L119 得到单位周期 $y$。[Lean 源码 · 选开群、取根与构造周期](/?file=src%2FLib%2FPadicHodge%2FCharacters%2FUnramifiedPeriods.lean&view=source&end=168#L149)

在 $\phi$ 的幂乘惯性元给出的稠密子群上，L119 给出 $g^{-1}y=\nu(g)y$，因为惯性因子上 $\nu$ 平凡，而 Frobenius 的幂与 Weil 次数满足 $a^f=\nu(\phi)$。一般 $g$ 的比值仍属于 $O$。用周期环的系数评价将所求恒等式化为闭条件，沿该稠密子群延拓，再由系数嵌入和 $y$ 的可逆性回到原比值。因此在所选开群上有 $gy=\nu(g)^{-1}y$。[Lean 源码 · 在稠密 Weil 元上检验后延拓](/?file=src%2FLib%2FPadicHodge%2FCharacters%2FUnramifiedPeriods.lean&view=source&end=178#L169)

将 $y$ 映到晶性周期环。在张量表示中，$y$ 的逆角色抵消系数模块上的 $\nu$，所以每个 $(1\otimes x)y$ 都是潜在晶性周期。因 $y$ 为单位，这些向量张成所需周期扩张，给出潜在晶性。对各系数嵌入评价该单位周期，得到非零的零次 Hodge–Tate 周期，故跳跃与平凡作用相同。对任一 Weil 对 $(s,k)$，L119 使周期上的合成作用固定 $y$，于是线性 Frobenius 在上述生成元上只留下标量 $\nu(s)$，从而 $X-\nu(s)$ 零化该作用。[Lean 源码 · 潜在晶性、跳跃与零化式](/?file=src%2FLib%2FPadicHodge%2FCharacters%2FUnramifiedPeriods.lean&view=source&end=193#L179)

[Lean 源码](/?file=src%2FLib%2FPadicHodge%2FCharacters%2FUnramifiedPeriods.lean&view=source&end=193#L154)
