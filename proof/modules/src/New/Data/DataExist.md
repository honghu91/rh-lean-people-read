# 主不等式所需的算术数据

这组参数同时规定大小尺度、分裂的辅助素数和厚位集合。下面分别构造厚位所需的无三项关系集合、乘积为主理想的素理想对，再检验它们能取在同一尺度下。 [算术数据的全部条件](/proof/notes?file=src%2FNew%2FData%2FAdmissibleData.lean#l22-data)

素理想的范数由 Frobenius 在二次整数上的作用决定。厚位从圆分扩张的无穷位群中选取，所需的生成元阶由二进赋值得到。 [数学证明 · 二次域中的素数分解](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean#l92-quadfieldq_eq_iff_legendresym_ne_neg_one) · [数学证明 · 圆分扩张的无穷位群](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l120-无穷位的交换群结构) · [数学证明 · 模二次幂的阶下界](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean#l86-two_pow_le_of_pow_eq_one)

## 两个离散构造

### L20 exists_three_term_free

设 $\phi:G\to H$ 为交换群同态，$g,c\in G$，$L>0$，且 $\phi(g)$ 的阶至少为 $(LM)^n$。要在陪集 $c\langle g\rangle$ 中构造 $T$，使

$$
|T|\ge \frac{M^n}{nM^2},\qquad
\phi(\tau/\sigma)^j=\phi(\rho/\sigma)^i
\ \Longrightarrow\ \phi(\tau/\sigma)=1
$$

对 $\sigma,\tau,\rho\in T$ 和 $0<i<j\le L$ 成立。若 $n=0$，可取单元素集合；若 $M=0<n$，可取空集。两种情形下，Lean 中分母为零的下界取值为零。以下取 $n,M>0$。

**在同一球面上取足够多的格点。** 在盒子 $\{0,\ldots,M-1\}^n$ 中，平方范数最多有 $n(M-1)^2+1\le nM^2$ 种。故至少一个球面上的格点数不小于 $M^n/(nM^2)$。令

$$
e(v)=\sum_{\ell=0}^{n-1}v_\ell(LM)^\ell
$$

为以 $LM$ 为底的编码，取这些格点的像 $cg^{e(v)}$。当 $LM>1$，编码在盒子内单射且小于 $(LM)^n$。当 $LM=1$，盒子只有一个点，编码为零。由 $\phi(g)$ 的阶，即使再施加 $\phi$，这些像也不重复，故 $T$ 保有同一基数下界。 [Lean 源码 · 最大球面与指数编码的单射性](/?file=src%2FNew%2FData%2FDataExist.lean&view=source&end=28#L16)

**排除指定比率。** 设 $\sigma,\tau,\rho$ 来自格点 $u,v,w$。群关系等价于 $\phi(g)^{j e(v)}=\phi(g)^{i e(w)+(j-i)e(u)}$。两侧指数的逐位数字最多为 $j(M-1)<LM$，所以两边都无进位且指数仍小于 $(LM)^n$。阶界给出指数相等，再得到每个坐标的等式 $jv=iw+(j-i)u$。令 $t=i/j\in(0,1)$。$v=(1-t)u+tw$，且三点的平方范数相等。恒等式

$$
\|(1-t)u+tw\|^2
=(1-t)\|u\|^2+t\|w\|^2-t(1-t)\|u-w\|^2
$$

迫使 $u=w=v$，所以 $\phi(\tau/\sigma)=1$。对每个允许的 $i,j$，同一球面和编码都适用。 [Lean 源码 · 无进位的指数等式与平方范数消元](/?file=src%2FNew%2FData%2FDataExist.lean&view=source&end=36#L29)

[Lean 源码](/?file=src%2FNew%2FData%2FDataExist.lean&view=source&end=36#L20)

### L41 exists_mul_principal

设域 $K$ 的类数为 $h$，有 $h+1$ 对非零素理想 $(I_i,J_i)$，每对的乘积为主理想。对第一因子的理想类使用抽屉原理，取 $i\ne j$ 使 $[I_i]=[I_j]$。因为 $[I_j][J_j]=1$，就有 $[I_i][J_j]=1$，故 $I_iJ_j$ 是主理想。 [Lean 源码 · 理想类乘法与抽屉原理](/?file=src%2FNew%2FData%2FDataExist.lean&view=source&end=45#L38)

## 拼成一组满足尺度的参数

### L49 exists_data

固定源码的参数 $P=(N_0,d)$ 与 $0<\varepsilon<1/100$。记大尺度为 $x$，令 $t=\log x$、$\delta=\varepsilon/6$、$W=e^{\delta t}$，并设置

$$
\log x_1=W,\qquad \log b=W^6 .
$$

取固定整数 $n>\max(99N_0d/\delta,6)$。随着 $t$ 趋于无穷，$W$ 大于所需的任意固定次数的 $t$ 的幂。因此 $W\ge(10^6t)^2$，$\log b\ge 10^6\log x_1$，且 $\log\log b=\varepsilon t$ 足够大。$100\varepsilon<1$ 给出 $100\log\log b\le t$，而 $6\log\log x_1=\log\log b$。这些验证数据的尺度条件。 [Lean 源码 · 固定指数并收集最终成立的各个界](/?file=src%2FNew%2FData%2FDataExist.lean&view=source&end=60#L47) · [Lean 源码 · 填入尺度字段](/?file=src%2FNew%2FData%2FDataExist.lean&view=source&end=104#L92)

**秩参数与窗口模数。** 取相邻的二次幂夹住 $e^{t/2}$。令较大的二次幂为 $m=2^{a+1}$，并令 $s=22(a+1)$。于是 $e^{t/2}\le m\le2e^{t/2}$，且 $s=22\log(m)/\log 2\le32t$ 对大 $t$ 成立。类似地取三次幂 $r$，使 $e^{5t}\le r\le3e^{5t}$。记

$$
c_s=\lfloor\log_3 s\rfloor+5,\quad
N_1=N_0\,3^{c_s}2^s,\quad
Q=M_\omega^2=(N_0d)^{2(s+6)} .
$$

从 $s\le32t$ 与 $n\delta>99N_0d$ 得 $\log Q=2(s+6)\log(N_0d)\le n\delta t$ 对大 $t$ 成立，即 $Q\le W^n$。另有 $2^s\le Q$。因此可对模 $Q$ 使用辅助素数窗口引理。对 $100\log b\le U\le2^s$，其前提 $W\le U\le W^n$ 成立，且引理给的宽度 $W$ 小于等于 $\sqrt{\log b}=W^3$。这验证了数据中的每个素数窗口。 [数学证明 · 长窗口的辅助素数定理](/proof/notes?file=src%2FLib%2FAnalytic%2FPrimes%2FAuxiliaryPrimes.lean#l69-exists_prime_modeq_one_log_mem) · [Lean 源码 · 选择相邻幂及控制模数](/?file=src%2FNew%2FData%2FDataExist.lean&view=source&end=74#L61) · [Lean 源码 · 窗口宽度比较](/?file=src%2FNew%2FData%2FDataExist.lean&view=source&end=103#L101)

**两颗素数的主理想关系。** 令 $K=\mathbb Q(\sqrt{-d})$，其类数为 $h$。对 $i=0,\ldots,h$ 取起点 $U_i=10W^6+2iW$。当 $W$ 充分大时，$W\le U_i\le W^n$ 且 $U_i+W\le11W^6$，各个宽度 $W$ 的窗口互不相交。在每个窗口中选 $p_i\equiv1\bmod Q$。因为 $N_1d\mid M_\omega$，也有 $p_i\equiv1\bmod N_1d$，故 $\chi_K(p_i)=1$，$p_i$ 在 $K$ 中分裂成两颗素理想 $I_i,J_i$，乘积为 $(p_i)$。对这一族应用上一条，得 $i\ne j$ 以及 $I_iJ_j=(\pi_G)$。取范数，$\pi_G\bar\pi_G=p_ip_j$。于是以 $g_0=p_i,g_1=p_j$ 填入数据，得到不同的两颗素数、规定同余式及 $b^{10}\le g_\ell\le b^{11}$。 [Lean 源码 · 窗口错开、分裂与类群选择](/?file=src%2FNew%2FData%2FDataExist.lean&view=source&end=83#L75) · [模数的整除关系](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l68-parametersm%CF%89 "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 核对两颗素数的大小和积的范数](/?file=src%2FNew%2FData%2FDataExist.lean&view=source&end=99#L92)

**厚位集合。** 记 $B_0=N_0\,3^{c_s}$，从由整数 $-1$ 标记的无穷位出发，乘以由 $B_0+1$ 标记的无穷位的非负幂。所有这些位在模 $B_0$ 的类都为 $-1$，因此满足数据要求的各个约数上的同余。将位点类映到模 $2^{s+1}$ 的单位群，记 $o$ 为 $B_0+1$ 的像的阶。由二进赋值引理，$2^s\le(B_0+2)o$。 [引用引理 · 模二次幂的阶下界](/proof/notes?file=src%2FLib%2FGeneral%2FNumberTheory%2FQuadFieldSplitting.lean#l86-two_pow_le_of_pow_eq_one) · [位点由所标整数给出剩余类](/proof/notes?file=src%2FNew%2FData%2FDifferent.lean#l193-parameterstwo_pow_dvd_n%E2%82%81 "从这组定义或引理的第一条中文小节开始") · [Lean 源码 · 取位点陪集及其生成元](/?file=src%2FNew%2FData%2FDataExist.lean&view=source&end=94#L84)

为应用球面构造，取 $J=2^k$ 为二次幂，使

$$
J^n\le 2^s/W\le (2J)^n.
$$

这样的 $J$ 存在，因为 $m\ge e^{t/2}$ 给出 $2^s=m^{22}\ge e^{11t}\ge W$。令 $L=324s$。由于 $3^{c_s}\le243s$、$s\le32t$，固定 $P,n$ 时 $L^n(B_0+2)$ 至多为 $t^{n+1}$ 的固定倍数，最终不超过 $W$。于是

$$
(LJ)^n
\le \frac{2^s L^n}{W}
\le \frac{2^s}{B_0+2}
\le o.
$$

应用球面构造，得到有指定同余的厚位集 $T$ 和规定的三项关系。基数下界为 $|T|\ge J^n/(nJ^2)\ge 2^s/(2^n n W J^2)$。又因 $J^n\le2^s/W\le W^n$，有 $J\le W$。对大 $t$，$2^n n 3^{c_s}\le W$，所以 $2^n n 3^{c_s}J^2\le W^3\le W^5$。故

$$
|T|\ge \frac{3^{c_s}2^s}{W^6}=\frac{\operatorname{towerDeg}(s)}{\log b}.
$$

这给出厚位数下界。将 $T$、两颗素数、$\pi_G$、各秩及上述三个尺度填入数据记录，即得所求。 [Lean 源码 · 指数无进位条件所需的阶界](/?file=src%2FNew%2FData%2FDataExist.lean&view=source&end=91#L84) · [Lean 源码 · 从球面点数到厚位下界](/?file=src%2FNew%2FData%2FDataExist.lean&view=source&end=108#L104)

[Lean 源码](/?file=src%2FNew%2FData%2FDataExist.lean&view=source&end=108#L49)
