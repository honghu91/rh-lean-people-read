# 匹配参数的权重比较与联合调和唯一性

记 $n=|R|$、$m=|C|$，$\eta_{r,c}=\sigma\varepsilon_r\varepsilon'_c$。行列中心参数分别为 $\xi_r,\xi'_c$，行相对权重为 $a_r=\Lambda_r-v_r$，列相对权重为 $a'_c=\Lambda'_c-v'_c$。最后将多项式在匹配位置取 $1$、在其他位置取 $0$ 的点求值，以这个值确定比例。 [数学证明 · 匹配参数的定义](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FOscillatorDefs.lean#l124-ismatch)

### L14 int_unit_val_eq_one_or_neg_one

若整数 $x$ 可逆，存在整数 $y$ 使 $xy=1$，于是 $|x||y|=1$，所以 $x=1$ 或 $x=-1$。 [Lean 源码 · 展开整数单位的两种取值](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean&view=source&end=15#L14)

### L24 polarisation_eq_of_isCompactPrimitive

设 $P$ 被紧行升算子和交换侧的列 Laplace 算子消去。记 $D_{ab}^s P=\sum_{\eta_{b,c}=s}X_{a,c}\partial_{b,c}P$ 为符号极化。固定同号行 $a,b$，对一正一负的列 $(c,d)$ 记 $U_{a;c,d}=-\partial_{a,c}\partial_{a,d}P$。用 Fischer 伴随将两个乘变量移到对侧成为偏导，得

$$
\langle D_{ba}^{-s}P,D_{ab}^sP\rangle_F
=N_{ab}:=\sum_{\eta_{a,c}=1,\ \eta_{a,d}=-1}
\langle U_{a;c,d},U_{b;c,d}\rangle_F .
$$

因为两个列指标异号，它们不同，移动偏导时没有额外的对角项。这个等式对 $s=\pm1$ 都成立。 [数学证明 · Fischer 内积中乘变量与偏导互伴随](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FFischerDecomposition.lean#l51-fischerinner_x_mul) · [Lean 源码 · 将两个极化算子的内积写成二阶导数配对](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean&view=source&end=35#L24)

若 $a\ne b$，参数 $l$ 单射，因此 $l_b<l_a$ 或 $l_a<l_b$。其中一个紧升算子消去 $P$，使相应的正极化等于交换指标的负极化。选择相应 $s$，上式的左侧是平方范数，故 $N_{ab}\ge0$。$N_{aa}$ 直接是二阶偏导的平方范数和，也非负。对每对 $(c,d)$，列 Laplace 条件给出 $\sum_{\varepsilon_b=\varepsilon_a}U_{b;c,d}=0$，因为交换后筛选出的正是这些行。于是 $\sum_{\varepsilon_b=\varepsilon_a} N_{ab}=0$，逐项非负迫使每个 $N_{ab}=0$。当 $s l_b<s l_a$，上式恰给 $\|D_{ab}^sP\|_F^2=0$，所以这一极化消去 $P$。 [Lean 源码 · 对同号行求和，用列 Laplace 条件消去非负配对](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean&view=source&end=43#L36)

若再有 $E_{aa}P=\Lambda_a P$，且 $k=s a_a\ge0$，对角算子公式给出 $D_{aa}^sP=D_{aa}^{-s}P+kP$。代入 $N_{aa}=0$，

$$
0=\|D_{aa}^{-s}P\|_F^2+
k\sum_{\eta_{a,d}=-s}\|\partial_{a,d}P\|_F^2.
$$

因此 $D_{aa}^{-s}P=0$，$D_{aa}^sP=kP$。再取 $\langle D_{aa}^{-s}P,P\rangle_F$，它等于上式中的偏导平方和，所以即使 $k=0$，所有反号偏导仍为零。 [Lean 源码 · 读出对角极化特征值和反号变量的消失](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean&view=source&end=48#L44)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean&view=source&end=48#L24)

### L51 FockDualPair.IsJointHighest.isPreJointHarmonic

联合最高向量非零，行侧已具有指定的最低紧型权重，列侧最高权条件蕴含紧升算子消失。逐个异号变量对的偏导为零，故对它们求和得到两侧 Laplace 算子也消失。这些正是初步联合调和的条件。 [Lean 源码 · 从逐项调和性导出 Laplace 和为零](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean&view=source&end=52#L50)

### L55 HCParam.HasGap.two_mul_lowestKType_sub_vacuumWeight

最低 $K$ 型为 $\lambda+\rho-2\rho_c$，其中 $l=2\lambda$，$\rho_c$ 只计同签名根。间隔条件中的奇偶性使定义中除以二的取整恰为整数。于是

$$
2\Lambda_r=l_r+\sum_j\varepsilon_r\varepsilon_j\operatorname{sgn}(l_j-l_r).
$$

另一方面 $v_r=\gamma-\#\{c:\eta_{r,c}=-1\}$，即 $2v_r=2\gamma-m+\sum_c\eta_{r,c}$。相减并用 $\xi_r=l_r-2\gamma+m$，得

$$
2a_r=\xi_r+\sum_j\varepsilon_r\varepsilon_j\operatorname{sgn}(l_j-l_r)-\sum_c\eta_{r,c}.
$$

[引用引理 · 最低紧型的两倍权重公式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FRigidity%2FCasimirBound.lean#l123-two_mul_lowestktype) · [Lean 源码 · 把负变量个数化成签名和并扣除真空](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean&view=source&end=60#L54)

### L64 IsMatch.hasLargeGap

变量数 $|\iota|=nm$。若 $A\le nm$，则 $500n^3+A\le500(n+m)^3$，由展开三次方得到。匹配参数满足右侧间隔阈值，因而也满足较小的阈值 $500n^3+A$。 [Lean 源码 · 将匹配间隔降为行群需要的阈值](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean&view=source&end=65#L64)

### L71 IsMatch.sum_cols_le_sum_rows

由两侧参数单射，匹配关系给出部分双射。假设每个匹配对满足 $G(c)\le F(r)$，未匹配行有 $F(r)\ge0$，未匹配列有 $G(c)\le0$。对匹配部分逐对比较，再加上两边各自未匹配的项，得 $\sum_c G(c)\le\sum_r F(r)$。 [Lean 源码 · 按匹配关系组织双重和，再比较未匹配项](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean&view=source&end=76#L71)

### L80 IsMatch.lowestKType_sub_vacuumWeight_eq_neg

固定匹配 $(r,c)$，写 $\tau=\eta_{r,c}$，于是 $\xi'_c=-\xi_r$、$\tau\xi_r>|n-m|$。对行 $j$、列 $d$ 分别记

$$
A_j=\varepsilon_r\varepsilon_j\operatorname{sgn}(l_j-l_r),\qquad
B_d=\varepsilon'_c\varepsilon'_d\operatorname{sgn}(l'_d-l'_c).
$$

用 L55 及交换后的版本，

$$
2(a_r+a'_c)=\sum_j(A_j+\eta_{j,c})+\sum_d(B_d-\eta_{r,d}).
$$

对另一匹配 $(j,d)$，令 $h=\operatorname{sgn}(\xi_j-\xi_r)$、$p=\varepsilon_r\varepsilon_j$、$q=\varepsilon'_c\varepsilon'_d$。中心参数相反给出两项分别为 $p(h+\tau)$ 和 $-q(h+\tau)$。当 $p=q$ 它们相消。当 $p\ne q$，$(j,d)$ 的匹配签名是 $-\tau$，它的中心值因此在与 $\xi_r$ 相对的区间，故 $h=-\tau$，两项仍相消。

未匹配行的中心绝对值小于 $n-m$，所以 $h=-\tau$，其行项为零。未匹配列同理，其列项为零。于是全部和为零，得到 $a_r=-a'_c$。 [Lean 源码 · 以匹配关系比较两个符号方向的权重和](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean&view=source&end=86#L78)

### L88 IsMatch.sign_mul_lowestKType_sub_nonneg

固定行 $r$ 和符号 $s$，假设 $s\xi_r>m-n$。设 $\Delta=n-m$，$t_j=s\xi_j$，$v_j=\lfloor(t_j+\Delta)/2\rfloor$。所有 $t_j+\Delta$ 都是奇数，且因参数单射而互异，故 $v_j$ 互异，$v_r\ge0$。因此 $S=\{j:0\le v_j\le v_r\}$ 有 $|S|\le v_r+1$。

在 L71 中对行、列分别取

$$
F(j)=\varepsilon_r\varepsilon_j\operatorname{sgn}(t_j-t_r)
+2\mathbf1_{j\in S}-1,\qquad G(d)=s\eta_{r,d}-1.
$$

$G(d)$ 只取 $0,-2$。若匹配 $(j,d)$ 中 $F(j)<0$，则 $F(j)=-2$，且 $j\notin S$。有两种可能。第一，$t_j<t_r$ 且行符号相同，此时 $v_j<0$，由匹配阈值 $|t_j|>|\Delta|$ 可知 $t_j<0$，故 $s\eta_{r,d}=-1$。第二，$t_j>t_r$ 且行符号相反，此时 $t_j>-\Delta$，匹配阈值迫使 $t_j>0$，再由异号行仍得到 $s\eta_{r,d}=-1$。因此总有 $G(d)\le F(j)$。

若行 $j$ 未匹配，则 $|t_j|<\Delta$，所以 $v_j\ge0$。若 $t_j\le t_r$，则 $j\in S$。若 $t_j>t_r$，差满足 $t_j-t_r<2\Delta\le2n$，由异号参数的间隔至少 $2n$，知行符号相同。两种情况下 $F(j)\ge0$。未匹配列自动有 $G(d)\le0$。这些验证使 L71 给出

$$
\sum_d s\eta_{r,d}
-\sum_j\varepsilon_r\varepsilon_j\operatorname{sgn}(t_j-t_r)
\le -\Delta+2|S|.
$$

代入 L55 得 $2s a_r\ge t_r+\Delta-2|S|\ge -1$，最后用了 $t_r+\Delta=2v_r+1$。左侧为偶整数，故必非负。 [Lean 源码 · 用同奇偶的中心参数计数，再用匹配比较得到权重符号](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean&view=source&end=97#L88)

### L107 IsMatch.unique

令 $x$ 为匹配位置取 $1$、其余变量位置取 $0$ 的点。先证每个非零初步联合调和多项式 $F$ 都满足 $F(x)\ne0$。若 $F(x)=0$，平移 $F_x(X)=F(X+x)$ 仍非零，且无常数项。取一个非零系数的最低次数单项式，次数为 $d>0$，选其中出现的变量 $(r,c)$。将该变量指数减一得到指标 $\mu$，则 $(\partial_{r,c}F_x)_\mu$ 是原系数乘正整数，非零。 [Lean 源码 · 平移到匹配点并选最低次数非零系数](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean&view=source&end=117#L107)

偏导与平移交换。考察任何形如 $\sum_i X_{b(i)}\partial_{a(i)}F=G$ 的极化等式，其中 $G=0$ 或 $G$ 是 $F$ 的标量倍。平移后在次数 $d-1$ 的指标 $\mu$ 处取系数，右边为零。左边所有还带变量因子 $X_{b(i)}$ 的项也为零，因为它们需要 $F_x$ 的更低次数系数。若该和恰有一个乘变量位于匹配位置，则唯一余项为对应 $\partial_{a(i)}F_x$ 的 $\mu$ 系数。这就排除了 $a(i)=(r,c)$。 [Lean 源码 · 用平移后的低阶系数隔离一个匹配方向的偏导](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean&view=source&end=122#L118)

记 $s=\eta_{r,c}$。若 $s\xi_r<n-m$，对符号 $-s$ 用 L88 和 L24 的对角结论，立即有 $\partial_{r,c}F=0$。所以只需考虑 $s\xi_r\ge n-m$。此时行 $r$ 必匹配某列 $c_0$，因为未匹配界为 $|\xi_r|<n-m$。匹配阈值再给 $s\xi_r>|n-m|$，匹配签名就是 $s$，故 $c$ 与 $c_0$ 同号。

若 $c=c_0$，用 L24 的对角极化 $D_{rr}^sF=(s a_r)F$。其中唯一的匹配乘变量是 $(r,c)$，由上一段排除。若 $c\ne c_0$ 且 $s l'_{c_0}<s l'_c$，交换侧的 $-s$ 极化消失式将列 $c$ 的偏导与列 $c_0$ 的乘变量相连。该和中匹配乘变量唯一，为 $(r,c_0)$，故同样排除。

剩余次序为 $s l'_c<s l'_{c_0}$。由于 $\xi'_{c_0}=-\xi_r$，有 $s\xi'_c<-s\xi_r<-|n-m|$，所以列 $c$ 必匹配一行 $r_0$，且 $s\xi_{r_0}>s\xi_r$。该匹配签名为 $s$，故 $r_0$ 与 $r$ 同号且 $s l_r<s l_{r_0}$。行侧消失的 $s$ 极化 $D_{r_0 r}^sF$ 中，唯一的匹配乘变量是 $(r_0,c)$，对应偏导正是 $(r,c)$，最后一种情形也排除。与所选非零偏导系数矛盾，证明 $F(x)\ne0$。 [Lean 源码 · 结合匹配顺序、极化消失及权重符号排除所有变量](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean&view=source&end=130#L123)

现在设 $P,Q$ 都满足初步联合调和条件。取 $b=P(x)/Q(x)$。多项式 $P-bQ$ 满足同一组线性微分与权重条件，且在 $x$ 处为零。若其非零，刚证的结论将推出在 $x$ 处非零，故 $P=bQ$。 [Lean 源码 · 比较匹配点的求值并消去两者之差](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean&view=source&end=132#L131)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicUnique.lean&view=source&end=132#L107)
