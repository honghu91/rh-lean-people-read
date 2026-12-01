# 本原标签、三次扭转与坏类型的份额

每个标签投影在群单位元处的系数，是其不可约表示在正则表示中所占的份额。以下用本原根计数和 Green 字符的次数下界，估计好标签族的投影。[Green 次数下界](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FLabelDegree.lean#l35-labelchar_degree_bounds)

### L29 IsPrimitiveLabel

次数 $r$ 的本原标签是不可约标签，并有一个根的乘法阶恰为 $q^r-1$，其中 $q=|k|$。由 Frobenius 轨道公式，其他根也具有相同乘法阶。[Lean 源码 · 定义](/?file=src%2FNew%2FTrace%2FBadShare.lean&view=source&end=30#L27)

### L35 IsPrimitiveLabel.scaleRoots

设 $a\in k^\times$ 满足 $a^M=1$，且 $M^2\mid q-1$。对本原根 $\xi$，令 $Q=q^r-1$。由于 $\xi$ 生成 $\mathbb F_{q^r}^\times$，可写 $a=\xi^j$。令 $d$ 为 $a$ 的阶，则 $d\mid M$，且 $Q/d\mid j$。

对任意素因子 $p\mid Q$，若 $p\nmid d$，必有 $p\mid Q/d$。若 $p\mid d$，由 $M^2\mid q-1\mid Q$ 得 $v_p(Q)\ge2v_p(M)>v_p(d)$，仍有 $p\mid Q/d$。故 $j+1$ 与 $Q$ 互素，$a\xi=\xi^{j+1}$ 仍有阶 $Q$。根缩放保持标签条件和不可约性，因此缩放后仍为本原标签。[根缩放的等价](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean#l13-scalerootsequiv) · [Lean 源码 · 证明](/?file=src%2FNew%2FTrace%2FBadShare.lean&view=source&end=41#L32)

### L45 IsPrimitiveLabel.isPrimitiveRoot_prod_roots

记 $e=1+q+\cdots+q^{r-1}=(q^r-1)/(q-1)$。每个根 $\xi$ 的 Frobenius 轨道列出全部 $r$ 个根，故根乘积等于 $\xi^e$，且指数与所取根无关。对一个本原根算阶，$\xi^e$ 的阶是 $(q^r-1)/e=q-1$，所以根乘积为底域单位群的生成元。[Frobenius 轨道](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FFrobeniusOrbits.lean#l85-aroots_eq_frobenius_orbit) · [Lean 源码 · 证明](/?file=src%2FNew%2FTrace%2FBadShare.lean&view=source&end=51#L43)

### L55 goodTuples

在有限位点族上枚举每个次数 $r$ 的首一多项式。保留满足两个条件的元组。每个分量均为合法标签，且没有满足 $x^M=1$ 的底域根。至少一个分量为次数 $r$ 的本原标签。[Lean 源码 · 定义](/?file=src%2FNew%2FTrace%2FBadShare.lean&view=source&end=57#L53)

### L64 exists_labelIdem_eq_off_irreducible

设 $r=3^{a+1}$、$q\equiv1\pmod9$，且 $S,T$ 各至多一个元素。先设 $c$ 是本原标签，取其本原根 $\xi$。底域的单位群为循环群，故恰有三个三次单位根 $u$。对每个 $u$ 把 $c$ 的根全乘以 $u$。因为 $3^2\mid q-1$，三种缩放所得标签仍本原。 [缩放保持标签本原](/proof/notes?file=src%2FNew%2FTrace%2FBadShare.lean#l35-isprimitivelabelscaleroots)

若两个缩放后的标签相同，缩放后的两根满足 $u\xi=(v\xi)^{q^i}$，其中 $0\le i<r$。两边立方得到 $\xi^3=(\xi^3)^{q^i}$。已知 $\xi^3$ 的 Frobenius 周期恰为 $r$，故 $i=0$，继而 $u=v$。于是三个标签互异，总可选出一个 $P$ 避开 $S\cup T$。[幂根的 Frobenius 周期](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean#l26-frobenius_conj_pow_injon) · [Lean 源码 · 选出避开的标签](/?file=src%2FNew%2FTrace%2FBadShare.lean&view=source&end=79#L64)

令 $\chi$ 为对应于该三次单位根的乘法字符，则 $\chi^3=1$，且 $\Xi_P(g)=\Xi_c(g)\chi(\det g)$。设 $g$ 的特征多项式可约。若 $\Xi_c(g)\ne0$，尖型支撑定理使特征多项式为不可约多项式 $Q_0$ 的 $j$ 次幂。可约性给 $j>1$，而 $j\mid r$，故 $3\mid j$。由常数项公式，

$$
\det g=\bigl((-1)^{\deg Q_0}Q_0(0)\bigr)^j
$$

是立方，故扭转因子为 $1$。若 $\Xi_c(g)=0$，扭转值也为零。在单位元上扭转保持字符次数，代入标签投影系数公式，得到两个投影在所有这类 $g$ 上的系数相同。若 $c$ 本身不本原，直接取 $P=c$ 即可满足此系数等式。[行列式扭转](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FLabelIdempotents.lean#l39-labelchar_mul_det) · [尖型支撑](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FCuspidalSupport.lean#l26-halliscuspidalexists_charpoly_eq_pow) · [Lean 源码 · 投影系数等式](/?file=src%2FNew%2FTrace%2FBadShare.lean&view=source&end=86#L80)

[Lean 源码](/?file=src%2FNew%2FTrace%2FBadShare.lean&view=source&end=86#L64)

### L92 bad_share_le

设有 $f$ 个大小同为 $q$ 的有限域，$1<r<q$ 且 $M\ge1$。设 $(1+M+2r)/q\le\varepsilon\le1$，$2r(2r\log q+1)L\le f$。记 $\mu=(1-r/q)/q^r\ge0$。Green 次数界给每个合法标签在单位元的投影系数至少为 $\mu$，因为该系数是表示次数的平方除以群阶。 [Green 字符次数的界](/proof/notes?file=src%2FLib%2FLocalGL%2FGreen%2FLabelDegree.lean#l35-labelchar_degree_bounds)

**剔除不合法分量。** 每个位置有 $q^r$ 个首一多项式。应排除的底域根包括 $0$ 和至多 $M$ 个 $M$ 次单位根。每个根令多项式含指定线性因子，至多对应 $q^{r-1}$ 个多项式。若多项式非平方自由，可写成 $A^2 B$，其中 $\deg A\ge1$，且两因子首一。固定 $\deg B$ 后，因 $\deg A+\deg B\le r-1$，这样的乘积至多有 $q^{r-1}$ 个。对至多 $r$ 种次数求和。因此合法数 $N_{\mathrm{ok}}$ 满足

$$
\mu N_{\mathrm{ok}}
\ge (1-r/q)\bigl(1-(1+M+r)/q\bigr)
\ge1-\varepsilon .
$$

[Lean 源码 · 逐位置计数](/?file=src%2FNew%2FTrace%2FBadShare.lean&view=source&end=124#L115)

**估计完全没有本原标签的元组。** $\mathbb F_{q^r}^\times$ 有 $\varphi(q^r-1)$ 个生成元。每个生成元的阶大于任何真子域的单位群阶，故最小多项式次数恰为 $r$。每个这样的最小多项式至多有 $r$ 个根，故本原标签数至少为 $\varphi(q^r-1)/r$。用 $n\le\varphi(n)(2\log n+1)$ 和 $q^r\le2(q^r-1)$，本原标签占所有首一多项式的比例至少为 $1/(2r(2r\log q+1))$。由于 $\mu\le q^{-r}$，在 $f>0$ 时，非本原首一多项式数乘 $\mu$ 至多为 $1-L/f$。[欧拉函数下界](/proof/notes?file=src%2FLib%2FGeneral%2FAnalysis%2FOstrowskiTaussky.lean#l12-le_totient_mul_log) · [Lean 源码 · 本原根计数](/?file=src%2FNew%2FTrace%2FBadShare.lean&view=source&end=114#L97)

**合并投影份额。** 好元组数至少为所有位置均合法的元组数减去所有位置均非本原的元组数。每个好元组的单位元系数至少为 $\mu^f$，因为其张量投影的系数是各位置对应系数的乘积。设 $e$ 为所有好元组投影之和，便有

$$
\Re e(1)\ge(1-\varepsilon)^f-(1-L/f)^f
\ge1-f\varepsilon-e^{-L}.
$$

最后用 Bernoulli 不等式和 $1-x\le e^{-x}$。若 $f=0$，好元组集合为空，前提迫使 $L\le0$，原不等式由 $1\le e^{-L}$ 成立。因此坏类型份额 $\Re(1-e)(1)$ 至多 $f\varepsilon+e^{-L}$。[Lean 源码 · 合并元组与估计补份额](/?file=src%2FNew%2FTrace%2FBadShare.lean&view=source&end=136#L125)

[Lean 源码](/?file=src%2FNew%2FTrace%2FBadShare.lean&view=source&end=136#L92)
