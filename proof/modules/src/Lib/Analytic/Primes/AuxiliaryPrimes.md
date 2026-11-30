# 在长窗口中选择辅助素数

算术数据的构造要同时满足素数的同余条件与大小条件。这里取固定的 $4\mid M$，证明对充分大的 $W$，若 $q=M^k\le W^A$、$k\ge2$、$W\le U\le W^A$，则存在素数 $p\equiv1\bmod q$，且 $U\le\log p\le U+W$。窗口定理先用 $1$ 附近的 $L$ 函数估计排除零点，然后以极大模原理推出存在性。 [选素数引理的应用](/proof/notes?file=src%2FNew%2FData%2FDataExist.lean#l49-exists_data)

## 统一的局部 L 函数估计

### L17 exists_norm_LFunction_le

给定 $0<r<1/9$，设 $\chi$ 是模 $q$ 的非主特征标、$\sigma=\operatorname{Re}s$，且 $|s-1|\le r$。由两种奇偶性的 Mellin 公式，$\Gamma_j(s)L(s,\chi)=\int_0^\infty\Theta_\chi(t)t^{s-1}\,dt$。$\Gamma_j$ 在此紧圆盘上有正的模下界。普通 theta 界与非主特征标的 theta 界合在一起给出

$$
|\Theta_\chi(t)|\le 3e\,e^{-t}\min(q,t^{-1}).
$$

对 $t\le q^{-1}$，因 $\sigma-r>0$，有 $q t^{\sigma-r}\le q^{1-\sigma+r}$。对 $t\ge q^{-1}$，因 $\sigma-r-1\le0$，也有 $t^{\sigma-r-1}\le q^{1-\sigma+r}$。而 $\sigma\ge1-r$，所以两种情形都给出

$$
|\Theta_\chi(t)t^{s-1}| \le 3e\, q^{2r}e^{-t}t^{r-1}.
$$

右端在 $t>0$ 可积。除以 $\Gamma_j$ 的正下界，再对两种奇偶性取共同常数，得到 $|L(s,\chi)|\le Cq^{2r}$。 [引用引理 · 两个 theta 界及 Mellin 恒等式](/proof/notes?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean#l52-summable_and_norm_gaussiantheta_le) · [引用引理 · 非主 theta 界与 Mellin 公式](/proof/notes?file=src%2FLib%2FAnalytic%2FDirichletTheta%2FMellinTheta.lean#l147-norm_gaussiantheta_char_le "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 取两种奇偶性并对 $t$ 分段](/?file=src%2FLib%2FAnalytic%2FPrimes%2FAuxiliaryPrimes.lean&view=source&end=31#L15)

### L36 eventually_mul_norm_deriv_entireL_lt

记 $\widetilde L_\chi$ 为源码去掉主特征标的极点后得到的整函数。要证对足够小的 $\eta>0$，在 $M^k\le\eta^{-A}$、$k\ge2$、$|s-1|\le\eta$ 的范围，一致有 $\eta|\widetilde L_\chi'(s)|<|\widetilde L_\chi(s)|$。预先选 $r>0$ 使 $2r<1/9$、$20rA<1$，以 $Kq^{4r}$ 表示上一条在半径 $2r$ 圆盘上的非主特征标界。 [主特征标的归一化](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadField.lean#l31-entirel) · [Lean 源码 · 选择小半径和统一常数](/?file=src%2FLib%2FAnalytic%2FPrimes%2FAuxiliaryPrimes.lean&view=source&end=45#L33)

**实特征标只产生有限多个整函数。** 若 $\chi^2=1$，它在单位群的平方上平凡。从模 $M^k$ 降到模 $M^2$ 的单位核中，每个元素都是平方。具体地，对核内的 $u=1+M^2t$，令 $a=(M/4)Mt$，这是模 $M^k$ 的环中由 $M$ 生成的幂零理想中的元素。方程 $c^2+c=a$ 有解 $c$ 于此理想中。可从 $c_0=0$ 迭代 $c_{j+1}=a-c_j^2$。相邻差每次多含一幂 $M$，因为 $c_j^2-c_{j-1}^2=(c_j+c_{j-1})(c_j-c_{j-1})$，最终稳定。于是 $(1+2c)^2=1+4a=u$，并且 $1+2c$ 是单位。Lean 在这一步使用幂零条件的提升引理。 [Lean 源码 · 单位核中的平方及下降](/?file=src%2FLib%2FAnalytic%2FPrimes%2FAuxiliaryPrimes.lean&view=source&end=52#L46)

因此 $\chi$ 由模 $M^2$ 的特征标诱导。$M^k$ 与 $M^2$ 的素因子相同，换模数时没有新增的缺失 Euler 因子，所以相应的 $\widetilde L_\chi$ 也是同一整函数。模 $M^2$ 的特征标只有有限多个，且它们的整化函数在 $1$ 处均非零。由连续性，对于这个有限集合，$\eta|f'(s)|<|f(s)|$ 在上述小圆盘上同时成立。特别地，记 $f_0$ 为主特征标的整化函数，则 $|f_0(1+\eta)|$ 在模 $M^k$ 变化时有共同上界。 [引用引理 · 整化函数在 $1$ 的非零性](/proof/notes?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean#l52-analyticat_entirel "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 换模数及对有限函数族取共同邻域](/?file=src%2FLib%2FAnalytic%2FPrimes%2FAuxiliaryPrimes.lean&view=source&end=55#L41)

**复特征标由乘积下界控制。** 若 $\chi^2\ne1$，$\chi$ 与 $\chi^2$ 均非主。对半径 $\eta\le r$ 的圆盘，围绕任意一点取半径 $r$ 的 Cauchy 圆，得到 $|L'(s,\chi)|\le Kq^{4r}/r$。若结论在 $s$ 处失败，则 $|L(s,\chi)|\le\eta Kq^{4r}/r$。线段 $[s,1+\eta]$ 位于同一圆盘，长度至多 $2\eta$，故

$$
|L(1+\eta,\chi)|\le 3\eta Kq^{4r}/r .
$$

另一方面，已有乘积下界

$$
1\le |L(1+\eta,1)|^3 |L(1+\eta,\chi)|^4 |L(1+\eta,\chi^2)|.
$$

主特征标的第一因子用 $|L(1+\eta,1)|=|f_0(1+\eta)|/\eta$。将上界代入，右端至多

$$
|f_0(1+\eta)|^3(3/r)^4 K^5\,\eta\,q^{20r}
\le |f_0(1+\eta)|^3(3/r)^4K^5\,\eta^{1-20rA}.
$$

因为 $1-20rA>0$，后者对足够小的 $\eta$ 小于 $1$，矛盾。这同时涵盖所有允许的 $k,\chi$。 [Mathlib 源码 · 三个 L 函数的乘积下界](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/NumberTheory/LSeries/Nonvanishing.lean#L306-L313) · [Lean 源码 · Cauchy 导数界、线段估计与乘积矛盾](/?file=src%2FLib%2FAnalytic%2FPrimes%2FAuxiliaryPrimes.lean&view=source&end=63#L56)

[Lean 源码](/?file=src%2FLib%2FAnalytic%2FPrimes%2FAuxiliaryPrimes.lean&view=source&end=63#L36)

## 去掉窗口前的有限和

### L69 exists_prime_modEq_one_log_mem

取 $T=\sqrt W$、$D=1/U$。因为 $q=M^k\le W^A=T^{2A}$，以上一引理的参数 $2A$ 及半径 $\eta=T^{-1}$，所有特征标的整化函数在 $|z|\le T^{-1}$ 的 $s=1+z$ 处都非零，且 $|z\widetilde L'_\chi(1+z)/\widetilde L_\chi(1+z)|<1$。令 $a_n=\Lambda(n)\mathbf1_{n\equiv1\bmod q}$，用特征标正交性和对数导数公式，得到

$$
F(z)=\frac{1-z\sum_{\chi\bmod q}(\widetilde L'_\chi/\widetilde L_\chi)(1+z)}
{\varphi(q)},\qquad
\frac{F(z)}{z}=\sum_{n\ge1}\frac{a_n}{n^{1+z}}\quad(\operatorname{Re} z>0).
$$

$F$ 在闭圆盘的邻域内解析，$F(0)=1/\varphi(q)$，且圆盘内 $|F(z)|\le2$。尤其 $0<D\le T^{-1}$，所以 $\sum a_nn^{-1-D}=F(D)/D\le2U$。此外 $\sum_{n=p^j,\ j\ge2}\Lambda(n)n^{-3/4}$ 有限，记其上界为 $B$。例如对同一素数先求几何级数，可用常数倍的 $\sum_{n\ge2}(\log n)n^{-3/2}$ 支配。Lean 由 Chebyshev 函数的素数幂余项估计取得同样的可和性。 [引用引理 · von Mangoldt 系数的对数导数恒等式](/proof/notes?file=src%2FLib%2FAnalytic%2FLandau%2FPolarLandau.lean#l58-lserieshassum_mul_vonmangoldt) · [Lean 源码 · 可和的素数幂及生成函数的界](/?file=src%2FLib%2FAnalytic%2FPrimes%2FAuxiliaryPrimes.lean&view=source&end=91#L69)

反设窗口 $[U,U+W]$ 中没有满足同余条件的素数。减去窗口以前的项，令

$$
H(z)=F(z)-z\sum_{\log n<U}a_n n^{-1-z},\qquad
G(z)=H(z)\exp\!\left(-2+Uz+\tfrac T4(1+Tz)^2\right).
$$

两者在圆盘邻域内解析。令 $x=\operatorname{Re}z$。在 $|z|=T^{-1}$ 的边界上，$\operatorname{Re}((1+Tz)^2)=2Tx(1+Tx)$。因此用于除掉增长的指数的实部为

$$
E=\operatorname{Re}\!\left(2-Uz-\tfrac T4(1+Tz)^2\right)
  =2-(U+\tau)x,\qquad
\tau=\tfrac W2(1+Tx)\in[0,W].
$$

比较 $n^{-1-z}$ 和 $n^{-1-\sigma}$ 的模时，只须验证 $(\sigma-x)\log n\le E$，就可用 $e^E n^{-1-\sigma}$ 支配。 [Lean 源码 · 减去窗口前有限和并计算边界指数](/?file=src%2FLib%2FAnalytic%2FPrimes%2FAuxiliaryPrimes.lean&view=source&end=109#L92)

- **当 $x\le D$。** 对 $\log n<U$，取 $\sigma=D$，有 $(D-x)\log n\le1-Ux\le E$，后一式因 $\tau x\le W/U\le1$。这一边界弧还有 $E\ge0$。于是有限和的贡献至多 $2U e^E/T$，加上 $|F|\le2$，得 $|H(z)|\le4U e^E/T$。
- **当 $x>D$。** 此时用绝对收敛的级数，将 $H(z)$ 写成 $z$ 乘 $\log n\ge U$ 的尾和。对 $\log n>U+W$，仍取 $\sigma=D$。因为 $D-x<0$，有 $(D-x)\log n\le(1+W/U)-(U+W)x\le E$。对 $U\le\log n\le U+W$，假设使所有非零项都来自素数的高次幂。取 $\sigma=-1/4$，得 $(-1/4-x)\log n\le-U/4-Ux\le E$，最后一步用 $\tau x\le T\le U/4$ 对大 $W$ 成立。由此 $|H(z)|\le (2U+B)e^E/T$，对 $W\ge B$ 亦至多 $4U e^E/T$。

两弧合起来，$|G|\le4U/T$ 于边界成立。极大模原理将界传到 $0$。但 $H(0)=1/\varphi(q)$ 给出

$$
|G(0)|=\frac{e^{T/4-2}}{\varphi(q)}.
$$

因为 $\varphi(q)\le q\le W^A$ 且 $U\le W^A$，若上界成立，就会有 $e^{T/4-2}\le4T^{4A-1}$。这对充分大的 $T$ 不可能。故窗口内确有满足条件的素数。 [Lean 源码 · 两条边界弧的不同级数估计](/?file=src%2FLib%2FAnalytic%2FPrimes%2FAuxiliaryPrimes.lean&view=source&end=119#L105) · [Lean 源码 · 用极大模界与中心值产生矛盾](/?file=src%2FLib%2FAnalytic%2FPrimes%2FAuxiliaryPrimes.lean&view=source&end=99#L92)

[Lean 源码](/?file=src%2FLib%2FAnalytic%2FPrimes%2FAuxiliaryPrimes.lean&view=source&end=119#L69)
