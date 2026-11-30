# 迹的一致极限保持局部条件

### L25 local_clauses_of_trace_limit

设连续表示 $r$ 满足迹配对非退化条件，且沿非平凡滤子，连续近似表示的迹线性组合一致收敛到 $r$ 的迹。假设在指定的位点，若该位点不在 $\ell$ 上方，各近似表示非分歧；若在 $\ell$ 上方，则对相应局部嵌入是晶体表示。先将一致收敛从群元素推广到 $\mathbb Z_\ell$ 群环。群环元素只有有限个非零系数，每个系数的范数至多一，故将各群元素上的误差按系数求和，仍落在同一个非阿基米德误差球内。这对原始迹以及按各多项式系数加权的迹均成立。由此得到传递矩阵关系的原则。设有限多个群环元素 $y_{\eta,j}$ 在每个近似表示中满足以 $c_{\eta,i,j}$ 为系数的零关系，而在 $r$ 中以固定 $b_j$ 为系数的同一和给出与 $\eta$ 无关的矩阵 $M$。再假设各组系数加权的近似迹一致收敛到用相应固定系数加权的极限迹。对任意群元 $g$，将 $y_{\eta,j}$ 右乘 $[g]$。由加权迹的一致收敛和近似端的零关系，常数 $\operatorname{tr}(Mr(g))$ 是趋于零的有限误差和，故为零。$M$ 属于群像的线性张成，由 IsTraceNondeg 得 $M=0$。在不在 $\ell$ 上方的情形，将此原则用于惯性元素的 $[s]-1$，即得 $r$ 的非分歧性。

在 $\ell$ 上方，取相应局部嵌入，记分解群为 $\Delta$。对每个 $\eta$，取一个有限自由群环像格 $L_\eta$，通过映射 $q_\eta$、$u_{\eta,o}$ 同时读取 $r$ 与各 $\rho_{\eta,i}$。各跳跃由作用于 $L_\eta$ 的表示的跳跃所界定，因为对任意向量代入的等变映射可将给定跳跃的 Hodge–Tate 形式拉回；若全部拉回为零，在单位元求值即得原形式为零。若指标集有限，有限个格便给出统一界。否则，按题设各近似表示有共同的跳跃多重集，再并入 $r$ 的有限跳跃集即可得到统一界。于是取 $d$ 界定所有跳跃的绝对值。沿 $\alpha(g)=\chi(g)^{-d}[g]$ 读取群环，Tate 扭曲后的跳跃全在 $[0,2d]$。近似表示经扭曲后仍为晶体。对杀掉同一批近似表示的群环元素，极限端的迹范数可由一致收敛控制到任意小。由迹极限定理，扭曲后的 $r$ 晶体，反扭曲得原表示晶体。 [群环的有限自由像格](/proof/notes?file=src%2FLib%2FPadicHodge%2FComparison%2FCrystallineLimit.lean#l221-exists_finite_groupring_quotient) · [迹极限的晶体性](/proof/notes?file=src%2FLib%2FPadicHodge%2FComparison%2FCrystallineLimit.lean#l247-iscrystalline_of_trace_limit)

固定嵌入和一个跳跃 $w$。在扭曲后读 $w+d$ 的重数。重数能写成同一个常数 $t$ 乘有限个基元素上的迹的线性组合，系数范数至多一。取基元素在群环中的提升。嵌入保持范数，所以两端的重数之差由 $|t|$ 乘群环上统一的迹误差所控制。用任意满足 $|t|\delta<\varepsilon$ 的正 $\delta$，得加权重数趋于 $r$ 的重数。传递假设 $h'$ 要求，当近似端的指定重数与实际重数满足关系 $R'$ 且加权实际重数有极限时，极限端的指定重数与该极限满足关系 $R$。以各近似表示的 JumpsRelAt 和刚证的收敛应用此假设，得 $r$ 的 JumpsRelAt。 [将跳跃重数表示为有限迹和](/proof/notes?file=src%2FLib%2FPadicHodge%2FLimit%2FHodgeTateProjectors.lean#l99-exists_uniform_trace_sum_eq_jump)

现设 $P,Q_{\eta,i}$ 的次数均小于 $n$，且按每项系数加权的迹满足题设收敛。离开 $\ell$，将杀灭条件写为 $[s]^j$ 的线性关系，对 $0\le j<n$ 用第一段的原则，即得 $P(r(s))=0$。在 $\ell$ 上方，固定 Weil 对 $(s,k)$，令 $\beta_o$ 为相应表示的线性 Frobenius。由 Lift.uniform_period_bound 取统一的 $\delta\in A_{\max}$，它在 $B_{\mathrm{cris}}$ 中可逆，且 $\delta\otimes1$ 在各扭曲格的不变周期的张成内。对每个 $j<n$，在格上将 $s^j$ 的线性 Frobenius 作用于 $(\ell^{kd})^{n-j}\delta\otimes1$，由 linearFrob_apply 与 tensorAction_periodTensorMap 取其整周期张量代表 $Y_{\eta,j}$。对任意 $\mathbb Z_\ell$ 线性形式 $f:A_{\max}\to\mathbb Z_\ell$，把读出的 $(f\otimes1)(Y_{\eta,j})$ 沿满射 $q_\eta$ 提升为群环元素 $y_{\eta,j,f}$。

对次数小于 $n$ 的任意多项式 $H$ 及表示空间中的向量 $v$，将每个 $Y_{\eta,j}$ 按 $H_j$ 加权并用 $u_{\eta,o}(\cdot)v$ 读取，再求和，得整周期张量 $M_{\eta,o,H,v}$。由 linearFrob_pow、baseChange_linearFrob 和扭曲公式，第 $j$ 项反扭曲引入 $\ell^{kdj}$，因此该张量在周期环中等于
\[
 \delta\,\ell^{kdn} H(\beta_o)(1\otimes v).
\]
而对任意 $f$，读取该张量得到 $\sum_{j<n}H_j\,u_{\eta,o}(q_\eta(y_{\eta,j,f}))v$。在近似端，取 $H=Q_{\eta,i}$，杀灭假设与 periodTensorMap_injective 使整周期张量为零，故每个 $f$ 给出一条群环矩阵零关系。在极限端，取 $H=P$，同一单射说明张量与 $\eta$ 无关，因为它在周期环中的值只由 $r,P,v$ 决定。因此对每个 $f$ 用第一段的传递原则，得到极限端的读数全为零。取 $A_{\max}$ 的 $\ell$ 进基坐标作 $f$，由 tensor_eq_zero_of_separating 得张量本身为零。消去 $\delta\ell^{kdn}$，得对每个 $v$ 均有 $P(\beta_r)(1\otimes v)=0$，由标量扩张的外延性得到 $P(\beta_r)=0$。 [Lean 源码](/?file=src%2FLib%2FPadicHodge%2FLimit%2FLocalLimit.lean&view=source&end=117#L25)
