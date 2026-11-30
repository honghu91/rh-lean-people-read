# 紧 Casimir 增长与矩阵单位作用的范数

仍记 $F_s$ 为由最高向量 $x$ 生成的滤过，$c_K(\nu)$ 为权 $\nu$ 的紧 Casimir 值。每个紧单位作用 $E_{cd}$ 的伴随为 $E_{dc}$，所以 $F_s$ 及其正交补都被紧单位作用保持。 [滤过的有限维性](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FHighestVectors.lean#l58-hcparamiskhighestfinite_filtration) · [酉伴随关系](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean#l20-isunitarycasimirge)

### L23 IsKInvariantForm

对有限算子族 $(J_i)$，要求存在 $D$ 与所有紧 $E_{cd}$ 对易，且 $\sum_i\langle J_i u,J_i v\rangle=\langle u,Dv\rangle$ 对所有 $u,v$ 成立。这个条件使算子族给出的半正定形式可直接与紧算子交换。 [Lean 源码 · 对易性与形式的表示元](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirGrowth.lean&view=source&end=24#L21)

### L28 IsKInvariantForm.mul_E

将算子族替换为 $(J_iE_{qp})_{p,q,i}$。用酉伴随条件移过 $E_{qp}$，新形式可由 $D'=\sum_{p,q}\varepsilon_p\varepsilon_q E_{pq}DE_{qp}$ 表示。系数仅依赖符号，故两端交换子配对相消，$D'$ 也与紧矩阵单位对易。 [双端交换子的恒等式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean#l60-glmodulecommute_e_sum_e_mul_mul_e) · [Lean 源码 · 验证新形式及其对易性](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirGrowth.lean&view=source&end=30#L28)

### L32 IsKInvariantForm.sum_inner_casimirK

把 $\sum_i\langle J_i u,J_i\Omega_K v\rangle$ 写成 $\langle u,D\Omega_K v\rangle$。展开 Casimir 后，每个紧项可交换 $D$ 与 $E_{cd}$，再用 $E_{cd}^*=E_{dc}$。于是得到

$$
\sum_i\langle J_i u,J_i\Omega_K v\rangle
=\sum_{i,c,d:\,\varepsilon_c=\varepsilon_d}
\langle J_i E_{dc}u,J_i E_{dc}v\rangle .
$$

[Lean 源码 · 展开 Casimir 后将紧作用移到内积左边](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirGrowth.lean&view=source&end=35#L32)

### L40 HCParam.IsKHighest.casimirK_bound_of_highest

设 $x$ 的最高权为 $\nu$，且 $U\subseteq F_s$ 是有限维紧稳定子空间。假设对任意 $|w|\le s$，只要 $E_wx$ 与 $U$ 内某个权 $\eta=\operatorname{wt}_\nu(w)$ 的 $K$ 最高向量内积非零，就有 $\beta\le\alpha c_K(\eta)$。要证明 $U$ 上的二次型下界，取 $A=\alpha D\Omega_K-\beta D$，并把它压缩到 $U$，得 $B=P_U A|_U$。形式的 Casimir 恒等式给出 $B$ 对称。因 $A$ 与紧矩阵单位对易，且 $U$ 与 $U^\perp$ 都稳定，$B$ 的各实特征空间也是紧稳定的。 [Lean 源码 · 构造对称压缩及验证特征空间稳定](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirGrowth.lean&view=source&end=56#L40)

在任一特征空间取最高向量 $z\ne0$。$z^\perp$ 对紧下降算子稳定，因为下降算子的伴随是消去 $z$ 的提升算子。若所有 $|w|\le s$ 都满足 $\langle E_wx,z\rangle=0$，下降稳定空间判据给 $F_s\subseteq z^\perp$，与 $z\in U$ 矛盾。因此有某个这样的 $w$ 内积非零。对角算子自伴，比较两边对角特征值，得 $z$ 的权恰为 $\eta=\operatorname{wt}_\nu(w)$。 [最高向量的选取](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FHighestVectors.lean#l26-hcparamexists_highest_vector) · [Lean 源码 · 用下降稳定性找到能测出 $z$ 的列表](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirGrowth.lean&view=source&end=60#L57)

若 $Bz=t z$，则

$$
t\|z\|^2=(\alpha c_K(\eta)-\beta)\sum_i\|J_i z\|^2\ge0.
$$

故各特征值 $t$ 非负，$B$ 半正定。展开 $\operatorname{Re}\langle y,By\rangle\ge0$，对 $y\in U$ 得到 $\beta\sum_i\|J_i y\|^2\le\alpha\operatorname{Re}\sum_i\langle J_i y,J_i\Omega_Ky\rangle$。 [Lean 源码 · 用最高权测试逐个验证特征值并展开结论](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirGrowth.lean&view=source&end=62#L50)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirGrowth.lean&view=source&end=62#L40)

### L68 HCParam.IsKHighest.norm_apply_le_of_mem_filtration

设 $x$ 的权满足 $|\nu_i|\le L$。对 $y\in F_s$，由矩阵单位展开立即得到 $\rho(X)y\in F_{s+1}$。用上一条取 $U=F_s$、$J=1$、$\alpha=-1$。对 $|w|\le s$，各权坐标的绝对值至多 $L+s$，而紧根和各坐标至多 $N$，所以 $c_K(\operatorname{wt}_\nu(w))\le N(L+s)(L+s+N)$。因此同一数乘 $\|y\|^2$ 是 $\operatorname{Re}\langle y,\Omega_Ky\rangle$ 的上界。 [Lean 源码 · 在有限维的 $F_s$ 上控制紧 Casimir](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirGrowth.lean&view=source&end=76#L68)

用符号将全 Casimir 的范数和分成紧项与非紧项，得

$$
\sum_{a,b}\|E_{ab}y\|^2
=2\operatorname{Re}\langle y,\Omega_K y\rangle-
\operatorname{Re}\langle y,\Omega y\rangle .
$$

第二项由酉条件给下界，且 $c_l\ge-N^3/4$。矩阵元 $|X_{ab}|\le\|X\|_{\rm op}$，对单位作用的范数和应用 Cauchy–Schwarz，得到

$$
\|\rho(X)y\|^2
\le N^2\|X\|_{\rm op}^2
\left(2N(L+s)(L+s+N)+N^3/4\right)\|y\|^2.
$$

放宽常数后开平方，即 $\|\rho(X)y\|\le(N+1)^4(L+1+s)\|X\|_{\rm op}\|y\|$。 [Casimir 的带符号范数和](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean#l169-isunitarycasimirgeinner_casimir) · [Lean 源码 · 应用范数和及 Cauchy–Schwarz](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirGrowth.lean&view=source&end=83#L76)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirGrowth.lean&view=source&end=83#L68)

### L94 mem_orthogonal_filtration_of_casimirK

设 $x$ 的权为最低权 $\Lambda$，且半参数 $\lambda$ 在异号坐标间有至少 $500N^3+A$ 的间隙。令 $c=c_K(\Lambda)$。要证明，若 $\Omega_Ka=\theta a$、$\theta-c\le s$ 且 $a\perp F_s$，则 $a$ 与所有 $F_t$ 正交。

首先，$a\perp F_{k+1}$ 蕴涵 $E_{pq}a\perp F_k$，因为其伴随将 $F_k$ 送进 $F_{k+1}$。取 $P$ 为到有限维 $F_0$ 的正交投影。其与紧算子对易，且 $P$ 的像上 $\Omega_K=c$。用 $J^{(0)}=(P)$ 并递归地在右边接上每个单位作用，得第 $k$ 层算子族 $J^{(k)}$。这些族都有紧不变形式。 [Lean 源码 · 正交层的后退性质及紧投影](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirGrowth.lean&view=source&end=110#L94) · [Lean 源码 · 递归生成不变族](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirGrowth.lean&view=source&end=119#L111)

**从第一层得交换子估计。** 当 $y\in F_1\cap F_0^\perp$ 时，能与其中最高向量配对的列表只能是一个非紧 $E_{pq}$。空列表给 $x\in F_0$，紧单位作用也在 $F_0$。该最高权于是为 $\Lambda+e_p-e_q$。Casimir 权不等式给 $l_p-l_q\ge-N^3-2$，而异号间隙迫使 $l_p-l_q\ge 2(500N^3+A)$。其紧 Casimir 值与 $c$ 的差为 $l_p-l_q+(2\rho_n)_p-(2\rho_n)_q+2$，至少为 $4N+2$。对族 $(P E_{pq})$ 使用上一条最高权测试，得紧能量至少为 $(c+4N+2)\sum_{p,q}\|P E_{pq}y\|^2$。 [最高权的 Casimir 不等式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean#l174-hcparamiskhighestcasimir_bound) · [Lean 源码 · 选取第一层的最高权并用大间隙定方向](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirGrowth.lean&view=source&end=139#L124)

对紧单位作用 $E$，把 $P E_{pq}E y$ 写成 $E P E_{pq}y+P[E_{pq},E]y$。第一项的范数平方和给 $c\sum_{p,q}\|P E_{pq}y\|^2$。交换子的平方和至多为 $4N\sum_{p,q}\|P E_{pq}y\|^2$，因为交换子只有两个带 Kronecker 指示的单位项，每个平方项计数至多 $N$ 次，再用 $\|u-v\|^2\le2\|u\|^2+2\|v\|^2$。从紧能量下界中扣除两个平方和，得到交叉项下界

$$
2\sum_{p,q}\|P E_{pq}y\|^2
\le 2\operatorname{Re}\sum_{p,q,E\ {\rm compact}}
\langle E P E_{pq}y,P[E_{pq},E]y\rangle.
$$

对任意 $a\perp F_0$，先投影到 $F_1$ 得这样的 $y$。其余部分垂直于 $F_1$，故经一个单位作用或一个交换子再经 $P$ 均为零。同一估计因而对 $a$ 成立。 [Lean 源码 · 展开投影的紧能量、估计交换子并传回原向量](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirGrowth.lean&view=source&end=133#L124)

**把估计传到任意层。** 归纳建立两件事。若 $a\perp F_k$，各 $J_i^{(k)}a=0$，且上述交叉项下界把 $P$ 换成任一 $J_i^{(k)}$ 后仍成立。若 $a$ 垂直于 $F_k$ 以下各层，记 $S_k(a)=\sum_i\|J_i^{(k)}a\|^2$，则 $S_k(a)=0$ 蕴涵 $a\perp F_k$，并有

$$
(c+2k)S_k(a)\le
\sum_{i,E\ {\rm compact}}\left(\|J_i^{(k)}Ea\|^2-\|[E,J_i^{(k)}]a\|^2\right).
$$

在第零层，零范数用 $P$ 检测正交，能量等式来自 $F_0$ 的 Casimir 值。传递第一件事时，$a\perp F_{k+1}$ 蕴涵 $E_{pq}a\perp F_k$。两个单位作用的交换子仍是单位作用的线性组合，故经 $J_i^{(k)}$ 后消失。同样处理单位作用与括号的交换，便把旧交叉项不等式变成新族的。传递第二件事时，若新族全为零，对各 $E_{pq}a$ 应用检测性质，再用 $F_{k+1}$ 是 $F_k$ 与各 $E_{pq}F_k$ 的和。对能量不等式也逐个应用旧估计。具体地，置 $B=J E E_{pq}a$、$C=[E,J]E_{pq}a$、$R=J[E_{pq},E]a$。新右端每项相对于旧右端的改变量为

$$
\|B+R\|^2-\|C-R\|^2-\|B\|^2+\|C\|^2
=2\operatorname{Re}\langle E J E_{pq}a,R\rangle .
$$

这些交叉项之和由第一件事控制，正好提供从 $2k$ 到 $2(k+1)$ 所需的 $2S_{k+1}(a)$。 [Lean 源码 · 归纳中的正交检测、平方展开和交叉项下界](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirGrowth.lean&view=source&end=123#L111)

**在特征向量上结论。** 对 $t$ 作强归纳。$t\le s$ 时由滤过单调性直接得到正交。$t>s$ 时由归纳已与所有较低层正交。在第 $t$ 层能量估计中舍去扣除的交换子平方，利用紧形式的恒等式和 $\Omega_Ka=\theta a$，得 $(c+2t)S_t(a)\le\theta S_t(a)$。因为 $\theta-c\le s<t$，必有 $S_t(a)=0$，从而 $a\perp F_t$。 [紧形式的 Casimir 恒等式](#l32-iskinvariantformsum_inner_casimirk) · [Lean 源码 · 比较特征值并强归纳](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirGrowth.lean&view=source&end=143#L140)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirGrowth.lean&view=source&end=143#L94)
