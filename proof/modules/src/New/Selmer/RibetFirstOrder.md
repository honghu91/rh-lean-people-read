# 一阶 Ribet 引理

### L20 HasTriangleCost

令 $Z$ 为函数子模，$\tau_j^+,\tau_j^-$ 及 $\phi_j^+,\phi_j^-$ 分别为配对的惯性元素和 Frobenius 元素，$I$ 为当前字符的指标集。要求存在检测集 $L$，满足两项条件。第一，对 $Z$ 中在 $L$ 上为零的函数，若较早的惯性值成对相等，且较早属于 $I$ 的 Frobenius 值也成对相等，则对当前 $j\in I$，$C$ 消去该对惯性值的差。第二，对任意子模 $S\subseteq Z$，若其成员在 $L$ 和全部惯性元素上为零，且在 $I$ 上满足 Frobenius 配对等式，则 $Z$ 限制到 $L$ 所得像的长度与 $S$ 模去其 $C$-挠子模后的长度之和至多 $b$。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FRibetFirstOrder.lean&view=source&end=24#L17)

### L30 exists_mem_fittingIdeal_block

设 $A=O[X_j]$，$N\subseteq A^s$ 是关系模。将消去 $\Phi^{-1}(N)$ 的模 $p$ 线性形式 $\Psi$ 逐点作用在 $z_g$ 上，得到函数 $c(g)=\Psi(z_g)$。因为 $p\Phi(O^n)\subseteq N$ 且 $p\ne0$，这些对偶形式可以检测 $\Phi$ 的值是否属于 $N$。用相对长度的 Fitting 引理扩充 $N$，使扩充后关系模的对偶函数都在 $L$ 上为零。把扩充后关系模的 Fitting 理想乘回原理想所需的因子，其赋值至多 $\operatorname{relLength}(Z,Z|_L=0)$。 [模余线性形式的检测引理](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean#l256-mem_of_forall_form_eq_zero) · [相对长度控制 Fitting 乘子](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean#l265-fittingidealexists_cost_le_rellength) · [Lean 源码 · 第一次应用相对长度](/?file=src%2FNew%2FSelmer%2FRibetFirstOrder.lean&view=source&end=38#L26)

依序令 $W_j=\Phi(z_{\phi_j^+})-\Phi(z_{\phi_j^-})$ 加入关系模。已加入的 $W_i$ 和 $\tau$ 与 $\phi$ 的系绳关系使先前惯性值相等。若较早 $i\notin I$，由 $X_iA^s\subseteq N$ 得到所需等式。三角条件给 $CX_jW_j$ 已在当前关系模，因此加入 $W_j$ 时只须为 Fitting 关系乘 $CX_j$。这一步在 $I$ 上累计乘 $C^{|I|}\prod_{j\in I}X_j$。 [Lean 源码 · 三角加入关系](/?file=src%2FNew%2FSelmer%2FRibetFirstOrder.lean&view=source&end=45#L38) · [Fitting 理想的三角引理](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean#l237-fittingidealtriangle)

再对加入 $j\in I$ 的全部 $W_j$ 后的关系模施加变量为零的条件。此时系绳关系强迫全部 $\tau$ 值为零，$W_j$ 强迫配对的 $\phi$ 值相等。第二次用相对长度引理扩充关系模，使剩余对偶函数都被 $C$ 消去。因为每个标准坐标向量模关系等于某个 $\Phi(z_g)$，故扩充后关系模含 $C$ 倍的每个标准坐标向量，Fitting 理想因而包含对角矩阵的行列式 $C^{|s|}$。乘第二次的长度乘子后，由 Fitting 理想在加上变量理想时的包含关系，可取一个元素 $D$ 落在加入全部 $W_j$ 后的 Fitting 理想，且其常数项等于乘回的元素的常数项。再乘三角因子和第一次的长度乘子，即得 $\big(\prod_{j\in I}X_j\big)G$ 落在原 Fitting 理想。两次相对长度之和至多 $b$，加上三角因子和对角行列式的赋值，得到 $v(G(0))\le b+(|I|+|s|)v(C)$。 [Fitting 理想与系数理想的和](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean#l219-fittingidealsup_smul_top_le) · [Lean 源码 · 常数项成本和最终元素](/?file=src%2FNew%2FSelmer%2FRibetFirstOrder.lean&view=source&end=55#L45)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FRibetFirstOrder.lean&view=source&end=55#L30)

### L67 IsTraceIdeal

系数代数 $S$ 包含各变量 $X_j$ 和各列表示的特征多项式系数。迹理想 $\mathcal J$ 包含 $p\operatorname{tr}u_x(g)$，还包含每对辅助惯性与 Frobenius 的关系

$$
\operatorname{tr}\big((u_x(\tau_k)-1)u_x(g)\big)
-X_{j(k)}\operatorname{tr}\big(((X-1)\epsilon_{j(k)})(u_x(\phi_k))\,u_x(g)\big).
$$

按 $k$ 和 $g$ 取所有这样的族。$j(k)$ 允许同一变量用于两份共轭数据。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FRibetFirstOrder.lean&view=source&end=71#L65)

### L75 IsRibetElement

行列式族 $\beta$ 属于 $S$，且可找 $f\in S$ 使 $f\beta\in\mathcal J$。在每个真正提升 $x\in\mathcal X$ 上，$\beta_x=0$，$f_x$ 的所有严格整除 $\prod_jX_j$ 的单项式系数为零。在指定的 $\pi$ 上，$\prod_jX_j$ 的系数等于 $d$。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FRibetFirstOrder.lean&view=source&end=77#L73)

### L91 ribet_first_order

在真正提升 $\mathcal X$ 上，$u_x$ 分成行块 $\rho_x$ 和 $t$ 个字符 $\xi_e$，其中 $\xi_0=1$。记 $\pi\in\mathcal X$ 为指定提升，$\Lambda=O[X_j:j\in J]$，记 $\psi_x,\eta_e$ 为行块和字符在 $\Lambda[G]$ 上的线性延拓。用 $\rho_x(\gamma_x)=y_x I$、$\xi_e(\gamma_x)=1$ 及 $y_x-1\in O^\times$，把 $(y_x-[\gamma_x])/(y_x-1)$ 在 $x$ 上逐个相乘，得元素 $k$。对任一 $x$，该乘积有一个因子在 $\psi_x$ 下为零，故 $\psi_x(k)=0$，而每个因子在 $\eta_e$ 下为 $1$，故 $\eta_e(k)=1$。再用 $a$ 处的字符值作插值。若 $C=w_e\prod_{i\ne e}(\xi_e(a)-\xi_i(a))$，取 $q_e=w_e\prod_{i\ne e}([a]-\xi_i(a))$，便有 $\eta_e(q_e)=C$ 且 $\eta_i(q_e)=0$ 对 $i\ne e$ 成立。此构造只需整除关系，也适用于字符值有重合的情形。 [Lean 源码 · 分离行和字符](/?file=src%2FNew%2FSelmer%2FRibetFirstOrder.lean&view=source&end=121#L91)

**关系模与行块行列式。** 取有限个群元素 $x_i$，使矩阵差族 $u(x_i)-1$ 张成全部矩阵差，并加入检测集 $s$ 和惯性元素 $\delta_v$。选坐标 $z(g)$ 表示 $u(g)-1$。令 $V$ 为系数行与 $[x_i]-1$ 的组合所定义的群代数线性映射，$w$ 为正规化组合的坐标行。记 $\mathcal T$ 为由所有右乘任一群元素后取迹落入 $\mathcal J$ 的元素生成的左模。取 $N=V^{-1}(\mathcal T+\ker(\eta_0)V(w))$。矩阵差的线性关系、余循环关系、$p$ 倍行与对应 $\tau$、$\phi$ 的约束，分别由零矩阵差和迹理想条件送进 $N$。对任一群元素 $g$，$( [g]-1 )w$ 也属于 $N$，因为 $\eta_0([g]-1)=0$。

将所有 $X_j$ 置零，并在 $\pi$ 的行块求值。因 $\rho_\pi(G)$ 张成矩阵代数，该求值满射。模 $p_0$ 后，任一消去 $N$ 的行对偶向量经 $z(g)$ 给出 $c(g)$。矩阵差与余循环关系使它成为满足矩阵差关系的余循环。$\tau$ 关系右侧带有 $X_j$，故置零后 $c(\tau_j)=0$。把正规化组合代入余循环，因 $\rho_\pi(\gamma_\pi)=y_\pi I$，有 $c(\gamma_\pi a)-y_\pi c(a)=c(\gamma_\pi)$，其余项有 $p_0$ 因子。从 $([\gamma_\pi]-1)w\in N$ 扣去相应的余循环关系，得到 $(y_\pi-1)c(\gamma_\pi)=0$。因 $y_\pi-1$ 是单位，所以 $c(\gamma_\pi)=0$。由 $c(x_i)$ 可恢复原对偶向量，故消去 $N$ 的向量模的长度至多 $b_0$。结合 $p_0\ne0$ 和 $b_0<v(p_0)$，矩阵行选择引理给出矩阵 $B_0$，各行都在 $N$ 内，且在 $\pi$ 的行块求值并置零后的行列式赋值至多 $b_0$。 [正规化组合](/proof/notes?file=src%2FNew%2FSelmer%2FRibetCramer.lean#l79-ribetnormaliser) · [矩阵行选择](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FBlockFittingBound.lean#l14-exists_rows_addval_det_le) · [Lean 源码 · 关系模和行块矩阵](/?file=src%2FNew%2FSelmer%2FRibetFirstOrder.lean&view=source&end=161#L122)

**字符上的余循环和块 Fitting 关系。** 在 $\eta_e$ 下求值，先舍去 $\delta_v$ 对应的坐标。消去投影后关系模的模 $p$ 对偶形式，通过 $z(g)$ 给出字符余循环。由矩阵差关系和标准基坐标的关系，它满足矩阵差的所有线性约束，并在各 $\delta_v$ 上为零。如果它是余边界 $c(g)=(\xi_e(g)-1)m$，则正规化组合的值为 $\big((1-y_\pi)(\xi_e(a)-1)+p_0C u\big)m$，其中 $u=\sum_g n(g)(\xi_e(g)-1)$ 来自正规化组合。由 $([g]-1)w\in N$，这个值乘以 $\xi_e(g)-1$ 后为零。若 $\xi_e(a)\ne1$，则 $e\ne0$，用字符 $0$ 给出的差可知 $\xi_e(a)-1\mid C$。因 $p_0$ 非单位、$1-y_\pi$ 为单位，提出 $\xi_e(a)-1$ 后的另一个因子仍为单位，故 $(\xi_e(a)-1)c(g)=0$。若 $\xi_e(a)=1$，结论直接成立。这验证了假设中对字符余循环施加的条件。 [Lean 源码 · 字符余边界条件](/?file=src%2FNew%2FSelmer%2FRibetFirstOrder.lean&view=source&end=184#L162)

把关系模再投影到原生成元坐标。消去此投影的对偶余循环，在检测点对应坐标上必为零，因为这些坐标已舍去。由检测假设，余循环全零。用 [模 $p$ 的对偶分离引理](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean#l256-mem_of_forall_form_eq_zero)，可为每个字符从 $N$ 选出在原生成元坐标投影为单位行的向量。依次修正各字符的取值，可以给这些坐标选取一组对所有字符同时为单位行的 $\nu_i$。每次用目标单位行与现有行之差作为修正系数，该差在已经处理的字符上为零。用 $\nu_i$ 消去原生成元坐标，剩下检测点坐标上的关系模。

令 $I_e=\{j:\operatorname{ty}(j)=e\}$，令 $\mathfrak q$ 为不整除 $\prod_jX_j$ 的单项式生成的理想，$P_{<e}=\prod_{\operatorname{ty}(j)<e}X_j$。把字符 $e$ 的关系模加上 $\bigl(\mathfrak q:P_{<e}\bigr)\Lambda^s$。对早于某个 $j\in I_e$ 且不在 $I_e$ 中的 $i$，类型单调性给 $\operatorname{ty}(i)<e$，故 $X_iP_{<e}\in\mathfrak q$。这给出三角 Fitting 引理所需的早期变量条件。约束中的 $\varepsilon_j(\xi_e(\phi_j))$ 模 $p$ 为 $1$，故配对关系的行可取为 $\tau$ 的值减 $X_j$ 乘以 $\phi$ 的值。引理给出多项式 $G_e$，满足 $v(G_e(0))\le b_e+(|I_e|+|s|)v(C)$。由 Fitting 理想在加上系数理想时的包含关系，可选出原关系模的块行列式的线性组合，与 $G_e\prod_{j\in I_e}X_j$ 之差属于 $\mathfrak q:P_{<e}$。按类型顺序展开各块乘积与主项乘积的差，每项含较早主项的变量因子 $P_{<e}$ 及当前块的误差，故都落入 $\mathfrak q$。由此字符块的乘积模 $\mathfrak q$ 同余于 $(\prod_eG_e)\prod_jX_j$。 [三角 Fitting 引理](#l30-exists_mem_fittingideal_block) · [Fitting 理想与系数理想的和](/proof/notes?file=src%2FLib%2FGeneral%2FAlgebra%2FFittingDuality.lean#l219-fittingidealsup_smul_top_le) · [Lean 源码 · 字符块与乘积的低次项](/?file=src%2FNew%2FSelmer%2FRibetFirstOrder.lean&view=source&end=223#L185)

**合并并提取系数。** 对块行列式线性组合的每一种指标选择，把惯性行、单位行 $\nu_i$、由各 $q_e$ 缩放的 Fitting 矩阵行排成矩阵 $M$。对每个 $x\in Y$，惯性行的 $V$ 像在 $u_x$ 下为零，因为 $o_v(u_x(\delta_v))(u_x(\delta_v)-1)=0$。因此惯性行也属于 $N$。其余行由 $N$ 的生成关系给出，所以可以用 $B=B_0+k(M-B_0)$。它在真正提升的行块上等于 $B_0$，在每个字符块上等于 $M$。字符块消去单位行后，惯性行和 $q_e$ 分别给出 $\prod_v o_v(1)$ 与 $C^{|s|}$，所以每块多出共同因子 $A_0=\prod_v o_v(1)\,C^{|s|}$。

用两次伴随矩阵的 Ribet 乘子引理。取其中的群代数元素为 $kq_0$ 乘以该指标选择的系数。它在行块和 $e\ne0$ 的字符块上为零，$\ker(\eta_0)$ 的元素左乘它后在第 $0$ 个字符块上也为零，因此符合乘子引理的求值条件。$kq_0$ 本身的迹为 $C$，第 $0$ 个字符块给出这个值。把各指标选择的乘子求和，就有 $f\beta\in\mathcal J$。对每个真正提升 $x$，提取块行列式并对各指标求和，模 $\mathfrak q$ 得到

$$
f_x\equiv C A_0^t\,\det(B_0^{\rho_x})\left(\prod_eG_e\right)\prod_jX_j .
$$

正规化矩阵 $u_x(V(w))$ 在平凡字符块上为零，因为 $V(w)$ 是 $[x_i]-1$ 的组合，故 $\beta_x=0$。上面的同余消去 $f_x$ 中所有严格整除 $\prod_jX_j$ 的单项式的系数。取 $x=\pi$，$\prod_jX_j$ 的系数 $d$ 为右侧系数多项式的常数项。将 $B_0$、各 $G_e(0)$、$A_0^t$ 和额外的 $C$ 的赋值相加，利用 $\sum_e|I_e|=|J|$，得到

$$
v(d)\le b_0+\sum_e b_e
+t\!\left(\sum_v v(o_v(1))+2|s|v(C)\right)+(|J|+1)v(C).
$$

[Lean 源码 · 合并字符和行并取系数](/?file=src%2FNew%2FSelmer%2FRibetFirstOrder.lean&view=source&end=245#L224) · [两次伴随矩阵的证明](/proof/notes?file=src%2FNew%2FSelmer%2FRibetCramer.lean#l40-exists_ribet_element_cramer)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FRibetFirstOrder.lean&view=source&end=245#L91)
