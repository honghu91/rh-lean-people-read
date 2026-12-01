# Iwahori 指数的相邻交换与排序

记 $I$ 为 pro-p Iwahori，$P=P_I$ 为其归一化平均。对角 $t$ 的算子写为 $A_t=\rho(D_t)P$。对占优 $t$，$PA_t$ 在 $I$ 固定空间上组成可交换的幺半群作用。指数 $(\xi,\ell)$ 意味着 $\ell A_t=\xi(t)\ell$ 对这些 $t$ 成立。写 $q$ 为剩余域基数、$|\varpi|=q^{-1}$，按从 $0$ 开始的坐标编号，

$$
\operatorname{torusChar}(\theta)(t)=\prod_i\theta_i(t_i)|t_i|^{N-1-i}.
$$

[指数条件与共同特征向量](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l244-isexponent "从这组定义或引理的第一条中文小节开始") · [对角特征标的归一化](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FCongruenceLevel.lean#l259-toruschar)

### L30 IsExponent.exists_sorted

设 $x$ 被 $I$ 固定，在单位对角上按 $\tau$ 作用，且任何保持各坐标单位特征的置换在 $x$ 上按标量作用。设 $(\operatorname{torusChar}(\theta),\ell)$ 是指数并且 $\ell(x)\ne0$。要找置换 $\sigma$，使 $|\theta_{\sigma(i)}(\varpi)|$ 非增，并同时找到在 $\rho(P_{\sigma^{-1}})x$ 上非零的相应指数。

**构造交换后的指数。** 假设已有 $\sigma$ 与指数 $(\xi,\ell)$，其中 $\xi=\operatorname{torusChar}(\theta\circ\sigma)$，$\ell(\rho(P_{\sigma^{-1}})x)\ne0$。取相邻 $i<j$，记 $s=(i\,j)$，$\pi=\sigma s$，$y=\rho(P_{\pi^{-1}})x$。写 $\lambda=\ell\circ\rho(P_s)$、$L=\lambda P$，则 $\lambda(y)\ne0$。新特征写为

$$
\xi'(t)=\xi(t\circ s)|t_i/t_j|.
$$

这个额外的模来自归一化指数 $N-1-i$ 与 $N-1-j$ 相差 $1$。再令 $w_k=\varpi$ 对 $k<j$，$w_k=1$ 对 $k\ge j$。它占优，并且 $w_j/w_i=\varpi^{-1}$。 [Lean 源码 · 单项式对角特征标换位后的修正因子](/?file=src%2FLib%2FLocalGL%2FIwahori%2FSortedExponents.lean&view=source&end=48#L30)

对占优 $t$，记 $r(t)=\log v(t_j/t_i)\ge0$。若 $r(t)\le1$，单项式平移公式给 $\lambda A_t=\xi(t\circ s)L$。若某向量 $z$ 被上方相邻变换 $U_{ij}(\mathcal O_F)$ 固定，L55 的分解还给 $Lz=\lambda z$，因为对每个 $k\in I$，$\rho(P_s k)z$ 在 $\ell$ 下与 $\rho(P_s)z$ 同值。若 $r(t)=0$，$A_tz$ 被这些上方变换固定，于是 $LA_t=\xi'(t)L$。 [单项式平移的指数公式](/proof/notes?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean#l117-isexponentapply_monomial_translate) · [Lean 源码 · 控制相邻对角比，并判定两种相邻变换的固定性](/?file=src%2FLib%2FLocalGL%2FIwahori%2FSortedExponents.lean&view=source&end=55#L42)

$A_wz$ 被下方相邻变换 $U_{ji}(\mathcal O_F)$ 固定，因为共轭到 $Pz$ 一侧后参数乘上 $\varpi$。若所有单位对角 $D_{ij}(-u^{-1},u)$ 在 $\ell(\rho(D_{ij}(-u^{-1},u))A_w z)$ 中给同一值 $C$，二次关系给

$$
q\,L A_w z=\xi(w\circ s)Lz+(q-1)C .
$$

若 $\ell(z)=0$，指数公式给 $\ell A_w z=0$，且单位对角公式使 $C=0$。此时 $LA_wz=\xi'(w)Lz$，因为 $|w_i/w_j|=q^{-1}$。对任意占优 $t$，若 $r(t)>0$，则 $t/w$ 仍占优且 $r(t/w)=r(t)-1$。由于 $L$ 含左平均，占优算子的乘法公式给 $LA_tz=LA_{t/w}A_wz$。对 $r(t)$ 归纳，用 $A_wz\in\ker\ell$ 和 $\xi'$ 的乘法性，得 $LA_tz=\xi'(t)Lz$ 对所有 $z\in\ker\ell$ 成立。 [相邻换位的二次关系](/proof/notes?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean#l66-quadratic_relation) · [Lean 源码 · 按相邻赋值差归纳](/?file=src%2FLib%2FLocalGL%2FIwahori%2FSortedExponents.lean&view=source&end=67#L56)

定义 $\ell'=L(A_w-\xi(w))$。$A_w-\xi(w)$ 将所有向量送入 $\ker\ell$。在 $L$ 中已经有左侧平均，可以用占优幺半群乘法交换 $A_w$ 和任意占优 $A_t$。因此 $\ell'A_t=\xi'(t)\ell'$，给出交换后的指数。 [Lean 源码 · 用一个算子差把输入送入旧指数的核](/?file=src%2FLib%2FLocalGL%2FIwahori%2FSortedExponents.lean&view=source&end=69#L68)

**证明交换不会使指数在新向量上消失。** 记 $\eta_i=\theta_{\sigma(i)}(\varpi)$、$\eta_j=\theta_{\sigma(j)}(\varpi)$，假设 $|\eta_i|<|\eta_j|$。我们有 $\xi(w\circ s)/\xi(w)=q\eta_j/\eta_i$。分两种情形检验 $\ell'(y)\ne0$。

若原坐标中的换位 $(\sigma i\,\sigma j)$ 不保持单位特征，则 $\ell(y)=0$。这是因为单位对角可移过置换。$\ell(\rho(P_{\sigma^{-1}})x)\ne0$ 使其单位指数必须与按 $\sigma$ 置换后的 $\tau$ 相等，同一指数在 $y$ 上非零则又必须与按 $\pi$ 置换后的 $\tau$ 相等，二者矛盾。由于 $\pi(i),\pi(j)$ 互异，$y$ 被上方或下方的整相邻变换固定。上方情形给 $Ly=\lambda y$，下方情形用二次关系且 $C=0$ 得 $qLy=\lambda y$。故 $Ly\ne0$。若 $\ell'(y)=0$，由核上的特征式便有 $\xi'(w)=\xi(w)$，即 $\eta_j/\eta_i=1$，矛盾。 [Lean 源码 · 用单位特征的比较和二次关系处理不保持 $\tau$ 的换位](/?file=src%2FLib%2FLocalGL%2FIwahori%2FSortedExponents.lean&view=source&end=78#L70)

若该换位保持单位特征，它按非零标量作用在 $x$ 上。于是 $y$ 与 $\rho(P_{\sigma^{-1}})x$ 成比例，合用两个相反次序的固定条件，得 $y$ 同时被上下整相邻变换固定。因此 $Ly=\lambda y\ne0$。对单位 $u$，把交换矩阵乘上相邻上方变换，再用两个方向的固定性和二次分解，得到 $\ell(\rho(D_{ij}(-u^{-1},u))y)=\lambda y$。将指数公式用于 $A_w$ 可把二次关系中的 $C$ 取为 $\xi(w)\lambda y$。若 $\ell'(y)=0$，则 $LA_wy=\xi(w)Ly$，代入二次关系得 $\xi(w\circ s)=\xi(w)$。这要求 $\eta_j/\eta_i=q^{-1}$，依然与严格上升矛盾。 [Lean 源码 · 由保持 $\tau$ 的换位得到两个方向的固定性及非零性](/?file=src%2FLib%2FLocalGL%2FIwahori%2FSortedExponents.lean&view=source&end=84#L79)

从恒等置换出发，逐次交换绝对值严格上升的相邻对。每次都得到在新移动向量上非零的指数。有限排序引理给出非增排列及所需指数。 [相邻交换排序](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean#l88-exists_antitone_of_swap) · [Lean 源码 · 对可行置换使用相邻交换排序](/?file=src%2FLib%2FLocalGL%2FIwahori%2FSortedExponents.lean&view=source&end=33#L30)

[Lean 源码](/?file=src%2FLib%2FLocalGL%2FIwahori%2FSortedExponents.lean&view=source&end=84#L30)

### L92 IsIwahoriEigen.exists_isExponent

设 $\rho$ 平滑且保持正定酉形式 $B$。令 $W$ 是 $x$ 的平移张成空间的 $I$ 固定部分，假设它有限维。若 $0\ne y\in W$ 是特征系统 $\xi$ 的占优 Hecke 共同特征向量，考虑 $W^*$ 中形如 $B(w,\cdot)|_W$ 的泛函，其中 $w\in W$。占优算子 $P\rho(D_t)$ 在 $W$ 上的伴随是 $P\rho(D_t^{-1})$，因为对固定向量 $P$ 可移过内积。因此泛函空间在各对偶算子下稳定，这些对偶算子也相互对易。 [Lean 源码 · 验证泛函空间的有限维稳定性和对易性](/?file=src%2FLib%2FLocalGL%2FIwahori%2FSortedExponents.lean&view=source&end=97#L89)

在此空间上，取值于 $y$ 的线性泛函非零，因为 $B(y,y)>0$，且它的特征系统是 $\xi$。用共同特征向量引理得到同一特征系统的非零 $B(w,\cdot)|_W$。因此 $P\rho(D_t^{-1})w-\overline{\xi(t)}w$ 与整个 $W$ 正交，而它也在 $W$ 内，故为零。再对任意 $z$ 用伴随性，得 $B(w,\rho(D_t)Pz)=B(P\rho(D_t^{-1})w,z)=\xi(t)B(w,z)$，所以 $B(w,\cdot)$ 在全表示上是指数。且 $w\ne0$ 给 $B(w,w)\ne0$。 [由取值泛函取得同特征系统的共同特征向量](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean#l106-exists_eigenvector_of_functional) · [Lean 源码 · 从对偶向量读出指数](/?file=src%2FLib%2FLocalGL%2FIwahori%2FSortedExponents.lean&view=source&end=101#L97)

[Lean 源码](/?file=src%2FLib%2FLocalGL%2FIwahori%2FSortedExponents.lean&view=source&end=101#L92)

### L108 exists_sorted_of_type

设 $x\ne0$，满足前述固定性、单位特征和置换条件，且表示酉、循环空间的 $I$ 固定部分有限维。取严格占优且 $U_s$ 注入的 $s$。在循环空间的 $I$ 固定部分取各单坐标单位对角具有 $x$ 的单位特征的子空间。它含 $x$，并因占优算子对易而稳定。取非零共同特征向量，记占优幺半群特征为 $\chi$。注入性使 $\chi(s)\ne0$。任意对角 $t$ 乘足够大的 $s^m$ 后占优，故可定义 $\chi(t)=\chi(s^mt)/\chi(s)^m$。若再增大 $m$，分子与分母乘上同一幂，故定义与选择无关。对两个对角同时选充分大的幂，乘法性也从占优幺半群传递，故这是全对角群的特征，写成 $\operatorname{torusChar}(\theta)$。由于单位上的模因子为 $1$，各 $\theta_i$ 在单位上正是 $\tau_i$。 [严格占优算子的注入性](/proof/notes?file=src%2FLib%2FLocalGL%2FIwahori%2FIwahoriInjective.lean#l85-exists_iwahoriheckehom_injective) · [Lean 源码 · 保持单位特征并延拓占优特征标](/?file=src%2FLib%2FLocalGL%2FIwahori%2FSortedExponents.lean&view=source&end=123#L108)

由特征向量得到指数 $\ell=B(w,\cdot)$，其中 $w$ 在循环空间且 $B(w,w)\ne0$。假设 $\ell(x)=0$。若对某置换 $\pi$ 有 $\ell(\rho(P_\pi)x)\ne0$，比较单位对角作用和指数公式。由于两者的单位特征已经相同，比较迫使 $\pi$ 保持坐标单位特征，故它在 $x$ 上按标量作用，与假设矛盾。所以每个这样的置换值都为零。对每个 $g$，用 Iwasawa–Bruhat 分解 $g=uD_tP_\pi k$，其中 $u$ 上三角幺元，$k\in I$。当 $m$ 充分大时，$D_{s^m}uD_{s^m}^{-1}\in I$ 且 $s^mt$ 占优。去掉左右两端的 $I$ 作用，单项式平移公式给出

$$
\ell(\rho(D_{s^m}g)x)=\xi(s^mt)\ell(\rho(P_\pi)x)=0.
$$

因此对循环空间中的每个向量，该左式最终为零，因为每个元素是有限个平移的线性组合。对其中的 $P w$，指数公式却给出 $\ell(\rho(D_{s^m})Pw)=\xi(s)^mB(w,w)\ne0$，矛盾。所以 $\ell(x)\ne0$。 [Lean 源码 · 以 Iwasawa 分解和严格占优幂排除在 $x$ 上消失](/?file=src%2FLib%2FLocalGL%2FIwahori%2FSortedExponents.lean&view=source&end=144#L131)

按相邻交换排序得到 $\sigma$ 和新指数 $\ell'$，在 $\rho(P_{\sigma^{-1}})x$ 上非零。对该向量取平均仍在循环空间内，而且 $\ell'P=\ell'$ 保持其非零取值。把 $\ell'$ 限制到循环空间的 $I$ 固定部分，得非零的共同特征泛函。用共同特征向量引理在原空间取得非零同系统向量，其特征系统为排序后的 $\operatorname{torusChar}(\theta\circ\sigma)$。 [相邻交换构造排序后的指数](/proof/notes?file=src%2FLib%2FLocalGL%2FIwahori%2FSortedExponents.lean#l30-isexponentexists_sorted) · [由共同特征泛函取得共同特征向量](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FCommonEigenvectors.lean#l106-exists_eigenvector_of_functional) · [Lean 源码 · 从非零的排序后指数取得循环空间内的特征向量](/?file=src%2FLib%2FLocalGL%2FIwahori%2FSortedExponents.lean&view=source&end=130#L124)

[Lean 源码](/?file=src%2FLib%2FLocalGL%2FIwahori%2FSortedExponents.lean&view=source&end=144#L108)
