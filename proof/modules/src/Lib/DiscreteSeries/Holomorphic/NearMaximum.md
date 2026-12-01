# 快速衰减的全纯形式在尖点附近的上界

### L27 exists_near_max

设非零自守形式 $F$ 快速衰减，在有限处有纯虚整数层 $\varsigma$。在每个无限嵌入 $w$，有 $0<\operatorname{Im}\Phi_w(\varsigma)\le c$。将正号坐标排在负号坐标前。全纯权 $u_w$ 的每个坐标绝对值至多 $B$，且任一正块权加 $1$ 不超过任一负块权。假设 $B\ge2,c\ge1$。要找 $z$ 使 $0<|F(z)|$，全局有 $|F|\le2|F(z)|$，并且任一满足 $|F(g)|\ge|F(z)|$ 的 $g$ 所移动的格，其第一极小值至少为 $(Bc)^{-1/2}$。 [Lean 源码 · 全部假设和显式极小值界](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FNearMaximum.lean&view=source&end=31#L22)

**分解复秩一扰动。** 固定一个无限处，记 $S=\operatorname{diag}(\varepsilon_j)$，$M=I-tvv^*S$，其中 $v^*Sv=0$。设 $y>1$、$0<\eta\le1/2$ 且 $1-\operatorname{Re}(t)\|v\|^2=y-\eta$。要找 $M=h b$，$h^*S h=S$，$b$ 为按 $o$ 的可逆上三角矩阵。置

$$
\tau=2\operatorname{Re}(t),\quad x_j=\varepsilon_j|v_j|^2,\quad
p(a)=1-\tau\sum_{o_j<a}x_j,\qquad
L_j=\log p(o_j+1)-\log p(o_j).
$$

因为正号排在前面且 $\sum_j x_j=0$，任一部分和介于 $0$ 与 $\|v\|^2/2$ 之间。因此 $p(a)\ge\min(1,y-\eta)>0$。令 $r_j=e^{-L_j/2}/p(o_j)$ 与 $\beta_j=\varepsilon_j\bar v_j r_j$。取上三角矩阵 $C$，对角项为 $r_jp(o_j)$，在 $o_i<o_j$ 时令 $C_{ij}=\tau v_i\beta_j$。其对角项非零。计算 $v^*SC$ 的第 $j$ 项，得到 $\beta_j(\tau\sum_{o_i<o_j}x_i+p(o_j))=\beta_j$，故 $v^*SC=\beta$。 [Lean 源码 · 构造正的主元与可逆三角矩阵](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FNearMaximum.lean&view=source&end=97#L80)

各向同性给 $M^*SM=S-\tau Svv^*S$，于是 $C^*M^*SMC=C^*S(C-\tau v\beta)$。括号中的矩阵严格上三角部分为零，故右侧在 $o_i<o_j$ 时为零。对角项为 $\varepsilon_j r_j^2p(o_j)p(o_j+1)=\varepsilon_j$，另一侧由 Hermite 对称性确定。得到 $h=MC$ 酉于 $S$ 且 $b=C^{-1}$。 [Lean 源码 · 检验三角校正后的 Hermite 型](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FNearMaximum.lean&view=source&end=118#L110)

**估计三角因子的权。** $b$ 的对角模是 $e^{L_j/2}$，故 $\log|\operatorname{diagChar}(u_w,b)|=\tfrac12\sum_j u_{w,j}L_j$。沿顺序望远镜求和得 $\sum_jL_j=0$，且 $\sum_{\varepsilon_j=1}L_j=\log(y-\eta)$。当 $\tau\le0$ 时，正号处 $L_j\ge0$，负号处 $L_j\le0$。用两块之间至少为 $1$ 的权间隙和总和为零，得 $\sum_j u_{w,j}L_j\le-\log(y-\eta)$。若只有一块，$v=0$ 且各 $L_j=0$，该式仍成立。当 $\tau>0$ 时符号反转，用 $|u_{w,j}|\le B$ 得 $\sum_j u_{w,j}L_j\le-2B\log(y-\eta)$。由于 $y-\eta>1/2$，$\log y-\log(y-\eta)\le2\eta$。两种情况均给

$$
|\operatorname{diagChar}(u_w,b)|\le e^{2B\eta}/\sqrt y.
$$

[Lean 源码 · 用两块的符号与权界估计对角特征标](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FNearMaximum.lean&view=source&end=109#L98)

**短向量给出周期的全纯曲线。** 设 $M_F=\sup_g|F(g)|$。由快速衰减和 $F\ne0$，该上确界有限且正。选 $z$ 使 $|F(z)|>M_F/2$。若 $|F(g)|\ge|F(z)|$ 而第一极小值小于 $(Bc)^{-1/2}$，由于阈值不超过 $1$，存在移动格中的非零向量 $v$ 满足 $\|v\|_{\rm arch}^2<1/(Bc)$。两个格向量的范数积小于 $1$ 时，其整数 Hermite 配对为零。对 $v$ 和自身用此结论，得它各向同性。令 $Y$ 是对应的阿代尔向量。变换

$$
t_\varsigma=I-\varsigma\,YY^*S
$$

因 $\bar\varsigma=-\varsigma$ 与各向同性而保持 Hermite 型。该变换经 $g$ 共轭后属于有理自守群，在有限处分量又由格的整性落入层 $\varsigma$ 的子群。利用左自守性与右层不变性，$F(g(h,1))$ 在无限处的 $h$ 左乘 $(t_\varsigma)_\infty$ 时保持不变。 [Lean 源码 · 从第一极小值选择各向同性格向量并验证层不变性](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FNearMaximum.lean&view=source&end=52#L36) · [范数积小于 $1$ 蕴涵配对为零](/proof/notes?file=src%2FLib%2FAdelic%2FReduction%2FFirstMinimum.lean#l65-form_eq_zero_of_norm_mul_lt_one)

在上半平面取矩阵曲线

$$
X_w(\zeta)=I-\Phi_w(\varsigma)(\zeta-i)Y_wY_w^*S,\qquad
a_w=\|Y_w\|^2\operatorname{Im}\Phi_w(\varsigma).
$$

每个 $a_w>0$，因为非零格向量经域嵌入及可逆矩阵作用后仍非零。又有 $\sum_w a_w\le c\|v\|_{\rm arch}^2<1/B$。在 $\zeta$ 处取 $\eta=a_w\le1/2$ 及 $y=1+a_w\operatorname{Im}\zeta>1$。由 $\Phi_w(\varsigma)$ 纯虚，秩一扰动的实部条件化为 $1-\operatorname{Re}(\Phi_w(\varsigma)(\zeta-i))\|Y_w\|^2=y-\eta$，故先前的三角分解适用。全纯权条件给出延拓 $\phi$，使在 $X_w(\zeta)=h_w b_w$ 时有 $\phi(X(\zeta))=(\prod_w\operatorname{diagChar}(u_w,b_w))F(g(h,1))$，且在这种矩阵元组处解析。因此 $\zeta\mapsto\phi(X(\zeta))$ 全纯，并满足

$$
|\phi(X(\zeta))|
\le M_F\prod_w\frac{e^{2Ba_w}}{\sqrt{1+a_w\operatorname{Im}\zeta}}
\le e^2M_F.
$$

当 $\operatorname{Im}\zeta\to\infty$ 时，第一上界趋于零。又因 $(Y_wY_w^*S)^2=0$，有 $X_w(\zeta+1)=(t_\varsigma)_wX_w(\zeta)$。三角分解中的 $b_w$ 可保持原值，$h_w$ 左乘无限处分量，故上一步的不变性使 $\phi(X(\zeta))$ 以 $1$ 为周期。 [Lean 源码 · 矩阵曲线、全纯延拓及一致界](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FNearMaximum.lean&view=source&end=67#L53) · [Lean 源码 · 用秩一平方为零验证周期](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FNearMaximum.lean&view=source&end=79#L76)

**圆盘上的 Schwarz 引理。** 令 $q=e^{2\pi i\zeta}$，周期曲线下降为穿孔单位圆盘上的全纯函数。上界与尖点处极限让它延拓到 $q=0$，取值为零。Schwarz 引理给其模至多 $e^2M_F|q|$。在 $\zeta=i$，$X(i)=I$，故 $|F(g)|\le e^{2-2\pi}M_F<M_F/2$，与所选 $g$ 矛盾。于是达到该近最大值的点均满足所述第一极小值下界。 [Lean 源码 · 延拓到圆心并在 $q(i)$ 应用 Schwarz 引理](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FNearMaximum.lean&view=source&end=75#L62)

[Lean 源码](/?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FNearMaximum.lean&view=source&end=118#L27)
