# 扭转 Voronoi 同余与统一的 Stickelberger 整数

### L15 Nat.ModEq.coprime_of_modEq_one

与 $1$ 模 $b$ 同余的自然数 $a$ 与 $b$ 的最大公因数等于 $\gcd(1,b)=1$。 [Lean 源码](/?file=src%2FLib%2FCyclotomic%2FVoronoi%2FStickelbergerInteger.lean&view=source&end=16#L15)

### L21 smul_bernoulli_mem_lifts

设 $N\ge1$，记 $B_n(T)$ 为 Bernoulli 多项式。对 $n$ 作强归纳，证明 $(n+1)!N^n B_n(T/N)$ 是整系数多项式。使用递推公式
$$
B_n(X)=X^n-\frac{1}{n+1}\sum_{k<n}\binom{n+1}{k}B_k(X).
$$
乘上 $(n+1)! N^n$ 后，首项变为 $(n+1)!T^n$。每个低阶项是 $(k+1)!N^k B_k(T/N)$ 乘以整数 $\frac{n!}{(k+1)!}N^{n-k}\binom{n+1}{k}$，因为 $k+1\le n$。低阶项由归纳假设整，$n=0$ 时和为空。因此所述有理多项式来自整系数多项式。 [Lean 源码](/?file=src%2FLib%2FCyclotomic%2FVoronoi%2FStickelbergerInteger.lean&view=source&end=26#L21)

### L31 IsStickelbergerBound

这个性质对自然数 $X$ 要求两件事。对每个素数 $\ell$，可取 $c\equiv1\pmod N$ 且与 $\ell$ 互素，使 $(c^e-1)(c^{e+1}-1)\mid X$。另外，对每个 $c\equiv1\pmod N$、每个特征零整域 $O$ 及满足 $\psi(-1)=-(-1)^e$ 的模 $N$ 特征 $\psi$，有一个 $w\in O$，使对任意与 $c$ 互素的正整数 $m$，
$$
(c^{e+1}-1)X\equiv 2w\sum_{0\le a<Nm}
   \left\lfloor\frac{ca}{Nm}\right\rfloor a^e\psi(a)\pmod{mO}.
$$
同一个 $w$ 用于所有这些 $m$。 [Lean 源码](/?file=src%2FLib%2FCyclotomic%2FVoronoi%2FStickelbergerInteger.lean&view=source&end=34#L31)

### L43 LFunction_neg_nat_eq_zero_iff

因为 $e\ge1$，在 $s=-e$ 可用 Dirichlet $L$ 函数的零点反射引理。若 $L(\chi,-e)=0$，则要么 $\chi$ 的 Gamma 因子在这里有极点，要么 $L(\chi^{-1},1+e)=0$。第二种情况由 $\operatorname{Re}(1+e)>1$ 时的非消失性排除。反过来，在此处有极点时，所用的 Gamma 因子在形式化中取值 $0$，用完成 $L$ 函数除以该因子的公式给 $L(\chi,-e)=0$。若 $\chi$ 偶，Gamma 因子对应 $\Gamma_{\mathbb R}(s)$；若 $\chi$ 奇，则对应 $\Gamma_{\mathbb R}(s+1)$。其极点条件分别是 $e$ 偶或 $e$ 奇，合起来就是 $\chi(-1)=(-1)^e$。  [含非原始特征的零点反射](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FZeroSymmetry.lean#l27-lfunction_one_sub_eq_zero) [Lean 源码](/?file=src%2FLib%2FCyclotomic%2FVoronoi%2FStickelbergerInteger.lean&view=source&end=49#L43)

### L58 voronoi_congruence

设 $f=Nm\ne0$。因为 $c\equiv1\pmod N$ 且 $(c,m)=1$，有 $(c,f)=1$，乘以 $c$ 置换模 $f$ 的余数。对 $0\le t<f$ 写 $k_t=\lfloor ct/f\rfloor$，令 $u_t=ct-fk_t$ 为 $ct$ 的标准余数。$u_t\equiv t\pmod N$，故 $\chi(u_t)=\chi(t)$。二项式展开给出
$$
u_t^{e+1}\equiv c^{e+1}t^{e+1}-(e+1)c^e f\,k_t\,t^e\pmod{f^2O}.
$$
逐项乘 $\chi(t)$ 再求和，利用 $t\mapsto u_t$ 的置换性质，就得到
$$
(c^{e+1}-1)\sum_t \chi(t)t^{e+1}
 \equiv (e+1)c^e f\sum_t k_t\,t^e\chi(t)\pmod{f^2O}.
$$

[Lean 源码](/?file=src%2FLib%2FCyclotomic%2FVoronoi%2FStickelbergerInteger.lean&view=source&end=66#L58)

### L70 exists_isStickelbergerBound

由 L21 取整系数多项式 $P(T)=(e+3)!N^{e+2}B_{e+2}(T/N)$。写 $D=(e+3)!(e+2)N$、$b(t)=P'(t)$。Bernoulli 多项式的求导和差分恒等式给出
$$
b(t)=DN^e B_{e+1}(t/N),\qquad
P(t+N)-P(t)=D t^{e+1}.
$$
在模 $N$ 的余数 $t$ 上置 $g(t)=2b(t_{\rm rep})+(-1)^e1_{t=1}+1_{t=-1}$，其中 $t_{\rm rep}\in[0,N)$。以 $U=(\mathbb Z/N)^\times$ 为行列指标，令 $T_{s,t}=g(t/s)$。对任意系数环中的特征 $\psi$，向量 $(\psi(t))_{t\in U}$ 的特征值为
$$
\lambda_\psi=\sum_{t\bmod N}\psi(t)g(t)
=2 B_\psi+(-1)^e+\psi(-1),\qquad
 B_\psi=\sum_{0\le t<N}\psi(t)b(t).
$$
在矩阵第 $s$ 行将 $t$ 换成 $su$，再用 $\psi(su)=\psi(s)\psi(u)$，即得到第一个等式。Dirichlet 特征在非单位余数上取零，故可把和扩到所有余数。

对复特征 $\chi$，Hurwitz 值公式 $\zeta(-e,x)=-B_{e+1}(x)/(e+1)$ 配上 $L(\chi,-e)$ 的 Hurwitz 展开给 $B_\chi=-D(e+1)L(\chi,-e)$。由 L43，若 $\chi(-1)=(-1)^e$，则 $B_\chi=0$ 而 $\lambda_\chi=2(-1)^e\ne0$。另一种奇偶性使修正项相消，但 $B_\chi\ne0$。因此每个复特征的特征值都非零。有限阿贝尔群 $U$ 的复特征组成函数空间的一组基，可由特征正交关系验证，因此 $T$ 的行列式非零。

令 $c_1=1+N$、$c_2=1+2N$，取
$$
X=|\det T|\prod_{i=1}^2(c_i^e-1)(c_i^{e+1}-1).
$$
因为 $e,N\ge1$，所有因子正。$c_1,c_2$ 均模 $N$ 同余于 $1$，且 $2c_1-c_2=1$。任一素数至少与其中一个互素，利用这个 $c_i$ 就得到第一项可除性。

现在固定满足第二项假设的 $O,c,\psi$。对特征向量等式左乘伴随矩阵、再取单位元坐标，利用 $\psi(1)=1$，得到 $\lambda_\psi\mid\det T$ 在 $O$ 中成立，故 $\lambda_\psi\mid X$。由奇偶性 $\lambda_\psi=2B_\psi$，写 $X=2u B_\psi$，其中 $u\in O$ 与 $m$ 无关。对任意符合条件的 $m$，令 $f=Nm$。把同一个和 $\sum_{0\le t<N+f}\psi(t)P(t)$ 分别按长度 $N,f$ 和长度 $f,N$ 切段，利用两个长度都是周期的倍数，得到
$$
D\sum_{0\le t<f}\psi(t)t^{e+1}
 =\sum_{0\le t<N}\psi(t)\bigl(P(t+f)-P(t)\bigr)
 \equiv f B_\psi\pmod{f^2O}.
$$
最后一步用整系数多项式的展开 $P(t+f)\equiv P(t)+f b(t)\pmod{f^2O}$。把 L58 的同余乘 $D$，代入上式。因 $f\ne0$ 且 $O$ 是特征零整域，可以消掉一个 $f$。若
$$
S=\sum_{0\le t<f}\left\lfloor\frac{ct}{f}\right\rfloor t^e\psi(t),
$$
就有 $(c^{e+1}-1)B_\psi\equiv D(e+1)c^e S\pmod{fO}$，因而也模 $mO$ 成立。两边乘 $2u$、令 $w=uD(e+1)c^e$，便得到所需的第二项。

最后给出大小界。置 $M=DN^e(e+1)!$、$d=\varphi(N)$、$Y=N+e+3$。对 $0\le t\le N$，Bernoulli 多项式的 Fourier 展开在 $e+1\ge2$ 时绝对收敛；估计各项得到
$$
|B_{e+1}(t/N)|\le
\frac{2(e+1)!}{(2\pi)^{e+1}}\sum_{n\ge1}n^{-(e+1)}
<17(e+1)! .
$$
于是 $|b(t)|<17M$，矩阵项绝对值至多 $34M+2\le64M$。用行列式展开得 $|\det T|\le d!(64M)^d$。由 $a\le2^a$、$a!\le a^a$，
$$
64M\le 2^{6+(e+3)^2+(e+2)+N(e+1)+(e+1)^2}\le 2^{4Y^2}.
$$
又有 $d\le N\le Y$，故 $|\det T|\le2^{Y^2+4Y^3}$。其余四个因子的积至多 $(c_1c_2)^{2e+1}\le2^{6Y^2}$。合并给出 $X\le2^{4Y^3+7Y^2}\le2^{Y^6}$，最后一步用 $Y\ge5$。 [带特征的 Voronoi 同余](/proof/notes?file=src%2FLib%2FCyclotomic%2FVoronoi%2FStickelbergerInteger.lean#l58-voronoi_congruence) · [负整数处的平凡零点](/proof/notes?file=src%2FLib%2FCyclotomic%2FVoronoi%2FStickelbergerInteger.lean#l43-lfunction_neg_nat_eq_zero_iff) · [Lean 源码](/?file=src%2FLib%2FCyclotomic%2FVoronoi%2FStickelbergerInteger.lean&view=source&end=117#L70)
