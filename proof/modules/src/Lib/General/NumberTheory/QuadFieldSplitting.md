# 二次域中的素数分解与二进同余

用 $Nw$ 表示有限位点 $w$ 的剩余域大小。对 $d\equiv7\bmod8$ 的素数，记 $K=\mathbb Q(\sqrt{-d})$，$\chi_K(p)=(p/d)$。证明分解准则时，先把剩余次数改写为 Frobenius 的阶，再用整数环的一元生成元检查这个作用。 [剩余次数的 Frobenius 判据](#l31-finplaceexists_q_eq_pow)

这里用到整数环由 $c_0=(1+\sqrt{-d})/2$ 生成。 [数学证明 · 整数环和不同理想](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean#l134-quadfielddifferent_eq_span_and_adjoin_c%E2%82%80)

## 由素理想到 Frobenius

### L15 FinPlace.exists_natCast_mem

给定数域 $F$ 和有理素数 $p$。由于 $\mathcal O_F$ 整扩张于 $\mathbb Z$，素理想 $(p)$ 在 $\mathcal O_F$ 中有上方素理想 $w$。它包含非零的 $p$，所以也是非零素理想，给出所求有限位点。 [Lean 源码 · 用整数环整扩张取上方素理想](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean&view=source&end=17#L14)

### L21 FinPlace.charP_quotient

若 $p\in w$，则 $p$ 在域 $\mathcal O_F/w$ 中为零。因为 $p$ 是素数且剩余域非零，其特征为 $p$。 [Lean 源码 · 由 $p$ 的像为零得到特征 $p$](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean&view=source&end=22#L21)

### L24 FinPlace.natCast_mem_iff_dvd

$n\in w$ 等价于整数 $n$ 在剩余域中为零。由剩余域的特征为 $p$，这恰好等价于 $p\mid n$。 [Lean 源码 · 剩余域中整数的核](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean&view=source&end=25#L24)

### L31 FinPlace.exists_q_eq_pow

设 $k_w=\mathcal O_F/w$，$f=[k_w:\mathbb F_p]$。作为 $\mathbb F_p$ 向量空间，它有 $p^f$ 个元素，故 $Nw=p^f$。Frobenius $x\mapsto x^p$ 的 $f$ 次幂是恒等映射。若其某个第 $r$ 次幂也是恒等，且 $0<r<f$，则 $X^{p^r}-X$ 在 $k_w$ 中有 $p^f$ 个根，多于它的次数，矛盾。因此 Frobenius 的阶恰为 $f$，其第 $n$ 次幂固定全域当且仅当 $f\mid n$。因商映射满射，可以在 $\mathcal O_F$ 的全部元素像上检查固定性。 [Lean 源码 · 有限域大小、Frobenius 的阶与商映射满射](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean&view=source&end=34#L29)

## 二次整数的 Frobenius 公式

### L36 QuadField.map_sqrtNegDInt_sq

在 $\mathcal O_K$ 中，整数 $\omega=\sqrt{-d}$ 满足 $\omega^2=-d$。环同态保持平方及整数的像，故 $\phi(\omega)^2=-d$ 在目标环中成立。 [Lean 源码 · 将平方关系映入目标环](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean&view=source&end=37#L36)

### L42 QuadField.chiK_two

补充律给出 $(2/d)=1$ 当 $d\equiv\pm1\bmod8$。这里 $d\equiv7\bmod8$，所以 $\chi_K(2)=1$。 [Lean 源码 · Legendre 符号在 $2$ 的公式](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean&view=source&end=43#L39)

### L45 QuadField.legendreSym_eq_pow_of_sq_eq_neg

设 $p$ 为奇素数，目标环特征为 $p$，且 $x^2=-d$。由二次互反律与 $d\equiv3\bmod4$，有 $(p/d)=(-d/p)$，当 $p=d$ 时两边也同为零。Euler 判据在 $\mathbb F_p$ 中将后一个符号表示为 $(-d)^{(p-1)/2}$。这个等式可沿 $\mathbb F_p\to R$ 传到目标环。因为 $x^{p-1}=(x^2)^{(p-1)/2}$，最后得到 $x^{p-1}=\chi_K(p)$。 [Lean 源码 · 二次互反、Euler 判据与奇素数的指数](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean&view=source&end=49#L45)

### L54 QuadField.eq_map_c₀_pow_iff

令 $a=\phi((1+\sqrt{-d})/2)$、$y=\phi(\sqrt{-d})$，故 $2a-1=y$。上一条给出 $y^p=\chi_K(p)y$。$\chi_K(p)$ 来自素域，取 $p$ 次幂保持它。因此迭代 Frobenius 得到 $y^{p^n}=\chi_K(p)^n y$。另一方面 $2a^{p^n}-1=(2a-1)^{p^n}=y^{p^n}$。由于 $2$ 在奇特征下是单位，$x=a^{p^n}$ 等价于 $2x-1=\chi_K(p)^n y$。 [Lean 源码 · 迭代 Frobenius 并消去 $2$](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean&view=source&end=60#L51)

### L63 primeNorm

令 $\chi=\chi_K(p)$。定义 $q$ 在 $\chi=-1$ 时取 $p^2$，其余情形取 $p$。对分裂型的应用使用这一数作为局部剩余域的大小。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean&view=source#L63)

### L66 nonsplitWeight

用上一条的 $q$ 定义实数权重 $\rho_p=(1+\chi_K(p)^2)/(2(q-1))$。把 $\chi_K(p)$ 的三种可能取值 $-1,0,1$ 代入，可得相应的权重 $1/(p^2-1)$、$1/(2(p-1))$、$1/(p-1)$，当 $p$ 是素数时，零值分支对应 $p=d$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean&view=source&end=67#L66)

### L69 chiK_cases

Legendre 符号 $(p/d)$ 在 $p$ 被 $d$ 整除时为 $0$。两数都是素数，这恰等价于 $p=d$。其余情况下，$p\bmod d$ 是非零平方或非平方，符号分别为 $1$、$-1$。 [Lean 源码 · 零值与两个非零值](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean&view=source&end=71#L69)

## 模二次幂的阶

### L77 two_pow_dvd_or_of_pow_eq_one

设 $o>0$ 且 $q^o\equiv1\bmod 2^{s+1}$。那么 $q$ 为奇数，且 $q^{2o}\equiv1\bmod 2^{s+1}$。选 $a=q$ 或 $a=-q$，使 $a\equiv1\bmod4$。若 $a=1$，所求的一个乘积已为零。否则写 $2o=2^b v$，$v$ 为奇数。因 $a^v-1=(a-1)(1+a+\cdots+a^{v-1})$ 的第二因子为奇数，有 $v_2(a^v-1)=v_2(a-1)$。随后平方 $b$ 次时，每次新因子 $a^{v2^j}+1\equiv2\bmod4$，所以每次恰加一次二进赋值。故

$$
v_2(q^{2o}-1)=v_2(a^{2o}-1)=v_2(a-1)+1+v_2(o).
$$

与左端至少为 $s+1$ 比较，得到 $2^s\mid (a-1)o$。按 $a=q$ 或 $a=-q$，这就是 $2^s\mid(q-1)o$ 或 $2^s\mid(q+1)o$。 [Lean 源码 · 用倍增指数和二进赋值的乘积公式](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean&view=source&end=82#L75)

### L86 two_pow_le_of_pow_eq_one

在上一条的前提下进一步设 $|q|>1$。此时 $(q-1)o,(q+1)o$ 都非零。$2^s$ 整除其中一个，因此小于等于它的绝对值。而两者的绝对值都不超过 $(|q|+1)o$，得 $2^s\le (|q|+1)o$。 [Lean 源码 · 从整除得到阶的下界](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean&view=source&end=88#L84)

## 二次域的素理想分解

### L92 QuadField.q_eq_iff_legendreSym_ne_neg_one

设 $w$ 在 $p$ 上方。由剩余次数的 Frobenius 判据，$Nw=p$ 等价于 Frobenius 在剩余域上恒等。因为 $\mathcal O_K=\mathbb Z[a_0]$，$a_0=(1+\sqrt{-d})/2$，检查 $a_0$ 在剩余域的像 $a$ 即可。若 $p=2$，等式 $a_0(1-a_0)=(d+1)/4$ 的右端为偶数，所以在剩余域中 $a(1-a)=0$，即 $a^2=a$。同时 $\chi_K(2)=1$。 [Lean 源码 · 用生成元测试 Frobenius 并处理 $p=2$](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean&view=source&end=101#L90)

若 $p$ 为奇数，由上面的 Frobenius 公式，$a^p=a$ 等价于 $(\chi_K(p)-1)y=0$，其中 $y$ 是 $\sqrt{-d}$ 的像。若 $\chi_K(p)=1$，等式成立。若 $\chi_K(p)=0$，则 $p=d$，$y^2=-d=0$，因剩余域是域而得 $y=0$，等式仍成立。若 $\chi_K(p)=-1$，则 $p\ne d$，所以 $y^2=-d\ne0$，且 $-2\ne0$。故等式不成立。合在一起，$Nw=p$ 恰等价于 $\chi_K(p)\ne-1$。 [Lean 源码 · 奇素数时按三个 Legendre 值判断](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean&view=source&end=104#L102)

[Lean 源码](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean&view=source&end=104#L92)

### L108 QuadField.prime_inert_or_eq_mul

给定 $w\mid(p)$。在 Dedekind 环中可写 $(p)=wJ_0$，其中 $J_0$ 为整理想。两个理想的范数之积是 $N((p))=p^2$。若 $J_0=\mathcal O_K$，则 $(p)=w$ 且 $Nw=p^2$，只有这一个位点，取 $J=w$。若 $J_0$ 为真理想，它和 $w$ 的范数都大于 $1$，所以两者范数都是 $p$。$J_0$ 的商环有素数个元素，因而是域，故 $J_0$ 也是素理想。取 $J=J_0$，得到 $(p)=wJ$，且素理想整除乘积的性质说明所有 $p$ 上方的位点都在 $\{w,J\}$ 中。这个表述也允许 $w=J$ 的分歧情形。 [Lean 源码 · 取理想商、比较范数和确定所有上方位点](/?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean&view=source&end=114#L106)
