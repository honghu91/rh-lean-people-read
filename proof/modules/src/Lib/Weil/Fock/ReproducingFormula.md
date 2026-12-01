# 由 theta 提升值恢复全纯实卷积

记 $v_P$ 为 Fock 多项式向量，$\Omega_{\gamma,e}$ 为实双对偶表示。本文先求正符号子式的代入和矩阵系数，再在大秩范围把卷积写成有限个 theta 提升值的线性组合。 [数学证明 · 实双对偶作用与多项式代入](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairReal.lean)

下文用到的全纯向量可由阶梯子式积构造。 [数学证明 · 阶梯子式的调和性与最高权](/proof/notes?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean#l191-staircase_harmonic_highest) · [数学证明 · 将各位联合最高向量合成全纯数据](/proof/notes?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean#l57-prod_mem_holomorphicdata)

### L27 linSubst_letterMinor

在无穷位 $\tau$，取行指标 $i(a)$ 均为符号 $\kappa$，列嵌入 $c$ 恰枚举符号为 $\kappa$ 的所有源指标。令 $M=(X_{\tau,i(a),c(b)})_{a,b}$。这些变量的 Hom 签名都为正。$\operatorname{pairHomInf}(u^{-1},1)$ 在该位的矩阵作用是 $Z\mapsto Zu_\tau$，所以其复线性块将所选变量代换为

$$
X_{\tau,i(a),c(b)}
\longmapsto \sum_{b'} u_{\tau,c(b),c(b')}\,X_{\tau,i(a),c(b')}.
$$

这是将 $M$ 右乘符号 $\kappa$ 主块的转置。多项式代入与取行列式交换，故子式乘上该主块的行列式。 [Lean 源码 · 以列嵌入重排行列式并识别矩阵乘法](/?file=src%2FLib%2FWeil%2FFock%2FReproducingFormula.lean&view=source&end=34#L27)

### L36 realInner_realPairWeil_eq_holMinorsPi

设 $P$ 只用 Hom 正坐标。令 $D_\pm(u_w)$ 为源酉元的正、负主子式，$n'_\pm$ 为目标的正、负坐标数。假设代入 $\operatorname{complexLinearPart}(\operatorname{pairHomInf}(u^{-1},1))$ 后，$P$ 的特征值为 $\lambda(u)=\prod_w D_+(u_w)^{\nu_w}D_-(u_w)^{c_w}$。因为任一异号二阶偏导都包含对负变量的偏导，$P$ 满足调和矩阵系数定理。 [数学证明 · 调和矩阵系数的代入公式](/proof/notes?file=src%2FLib%2FWeil%2FFock%2FFockHarmonicCoeff.lean#l121-fockmatrixcoeff_eq_realinner) · [Lean 源码 · 用正变量支撑验证调和条件](/?file=src%2FLib%2FWeil%2FFock%2FReproducingFormula.lean&view=source&end=48#L36)

对 $u^{-1}$ 使用特征值条件，再反向代入 $\operatorname{complexLinearPart}(\operatorname{pairHomInf}(u,1))^{-1}$，得特征值 $\lambda(u^{-1})^{-1}$。这些主子式均非零，故可取逆。该因子位于内积第一变量，故取共轭。由 $D_\pm(u_w^{-1})=\overline{D_\pm(u_w)}$，结果是 $\prod_w D_+(u_w)^{-\nu_w}D_-(u_w)^{-c_w}$。 [酉元符号主子式非零](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FBlockDiagonalDet.lean#l16-uprincipalminor_sign_ne_zero)

在 $Z\mapsto Zu_w^{-1}$ 的负 Hom 坐标块上，每条正目标行贡献 $D_-(u_w^{-1})$，每条负目标行贡献 $D_+(u_w^{-1})$。于是调和矩阵系数定理另给因子 $\prod_w\overline{D_-(u_w)}^{-n'_+}\overline{D_+(u_w)}^{-n'_-}$。实角色还乘 $\prod_w(\det u_w)^{-e_w}$。

用补主子式恒等式 $D_-=(\det u_w)\overline{D_+}$、$|\det u_w|=1$，三个因子在每个位合成 [Jacobi 的补主子式恒等式](/proof/notes?file=src%2FLib%2FGeneral%2FLinearAlgebra%2FHuaIntegral.lean#l140-jacobi_complementary_minor)

$$
(\det u_w)^{n'_+-c_w-e_w}
D_+(u_w)^{-(\nu_w+n'_+)}
\overline{D_+(u_w)}^{-(c_w+n'_-)}.
$$

设 $v_w$ 的正、负权重分别为 $-\nu_w-c_w-e_w$ 与 $n'_+-c_w-e_w$，$k_w$ 的正、负权重分别为 $-(c_w+n'_-)$ 与 $0$。在签名块上常值的权重 $(a,b)$ 对应主子式公式 $(\det u_w)^b/D_+(u_w)^{b-a}$。因此乘上单位群元处的系数 $\langle v_P,v_P\rangle$ 后，得到 $\langle v_P,\Omega_{\gamma,e}(u,1)v_P\rangle=\langle v_P,v_P\rangle\,m_v(u)\overline{m_k(u)}$，其中 $m_v,m_k$ 为各位全纯主子式函数的乘积。 [数学证明 · 对符号块常值的权重主子式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicMinor.lean#l16-holminors_ite_sign) · [Lean 源码 · 用补主子式合并行列式幂](/?file=src%2FLib%2FWeil%2FFock%2FReproducingFormula.lean&view=source&end=52#L49)

[Lean 源码](/?file=src%2FLib%2FWeil%2FFock%2FReproducingFormula.lean&view=source&end=52#L36)

### L57 prod_letterMinor_mem_holomorphicData

设源签名为 $(p,q)$，目标全正且维数 $n'$，给定行嵌入 $i:p\hookrightarrow n'$。每个位的多项式取正列子式 $\det(X_{w,i(a),\operatorname{inl}(b)})$ 的 $d$ 次幂。将这些相同子式按 $d$ 个层读入联合最高权定理。行和列各自无重复，所有选中列均为正，且取了全部正列，所以同符号内的闭包条件成立。目标侧用常值的排序参数，所需闭包条件也成立。该定理给出多项式非零、两侧调和并为联合最高权向量。

源侧真空权重为正列 $0$、负列 $n'$。每层在交换后的振子作用下使正列权重减 $1$，负列不变，故总权重为正列 $-d$、负列 $n'$。对各无穷位张量使用调和最高权推出全纯数据的定理，得到 $v_Q$ 的全纯性。 [引用引理 · 分层子式积是联合调和最高权向量](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FTheta%2FJointHarmonicExists.lean#l60-islayeringjoint_highest_prod_det) · [引用引理 · 各位联合最高权给出全纯 Fock 数据](/proof/notes?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean#l57-prod_mem_holomorphicdata) · [Lean 源码 · 代入正列子式和重复层数](/?file=src%2FLib%2FWeil%2FFock%2FReproducingFormula.lean&view=source&end=62#L54)

### L64 realPairWeil_mem_span_pairedDetProd

取上条的正列变量矩阵 $X_w$，并令 $Y_w=\Phi_w(Y)$，其中 $Y$ 在数域上可逆。考虑目标全正酉元 $y_w$ 的作用。紧群的代入公式把各子式读成 $y_w^{\mathsf T}X_w$ 在指定行上的子式，另乘全局标量。

因 $Y_w$ 可逆，写 $y_w^{\mathsf T}=M_wY_w$。每一行都是 $Y_wX_w$ 各行的线性组合。对每个子式使用行的多线性，将它展开为 $Y_wX_w$ 的所有选行子式的线性组合。再对每个位的 $d$ 份子式相乘，展开为由选行列表 $I(w,k)$ 编号的乘积。每个乘积正是 $\operatorname{pairedDetProd}$ 对 $Y_w$ 的相应选行矩阵的值。映到 Fock 向量仍线性，所以目标实群作用后的向量在这些向量的张成空间。 [数学证明 · 紧群的行列式角色与代入](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairReal.lean#l54-realpairweil_polyvector) · [Lean 源码 · 先分解目标矩阵，再对选行行列式作多线性展开](/?file=src%2FLib%2FWeil%2FFock%2FReproducingFormula.lean&view=source&end=75#L64)

### L84 letterPoly_highestVector_holomorphic

在每个位取指定权重的 Weyl 最高向量。将其定义中的排列阵列展开，得到按 $l'_a=c\cdot\operatorname{equivFin}(a)$、以符号 $c$ 排序的领先行子式。字母代入把第 $j$ 个列字母送到签名为 $c$ 且序号 $o=j$ 的列变量，所以得到只用一个列符号的阶梯子式积。高度 $j$ 的子式有 $\kappa_\tau(j)$ 份。因 $\kappa_\tau(j)=0$ 当 $j$ 超过该符号的列数，所有出现的子式都能选足列。只有一个列符号，正、负两套子式的行数相容条件自动成立。

由阶梯联合最高权定理，所得各位多项式非零、联合调和，并有显式源权重

$$
u_{\tau,i}=-w_\tau+n'\mathbf1_{s_i=-1}
-s_i\mathbf1_{s_i=c}\sum_{o_i<j<n'}\kappa_\tau(j),
$$

其中 $w_\tau$ 是定理的扭转权重在此位的值。指定的正优先序和 $l$ 的同符号顺序满足全纯数据定理的条件。用该定理合成无穷位，得到 $Q\ne0$ 且 $v_Q$ 以这个阶梯权重全纯。 [阶梯子式积的非零性、调和性与最高权](/proof/notes?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean#l191-staircase_harmonic_highest) · [Lean 源码 · 展开 Weyl 最高向量的字母代入并用阶梯定理](/?file=src%2FLib%2FWeil%2FFock%2FReproducingFormula.lean&view=source&end=92#L79)

### L100 reproducing_formula_modKernel

设源空间 $S$ 的秩为 $n$，目标 $T=I_{n'}$ 全正定且 $n'>2n$。取非平凡主模 $\mathfrak m=(N)$，$N\ne0$，两个角色的有限温和部分均平凡。设 $v_0=v_{Q_0}\ne0$ 为具有权重 $u$ 的全纯 Fock 向量，$u$ 对正优先序 $O$ 为 $K$-占优，且 $m=\operatorname{holMinorsPi}(u)$ 在实群上可积。给定坐标嵌入 $e:n\hookrightarrow n'$，以模 $\mathfrak m$ 的嵌入矩阵 $J_e$ 的单点指标作为有限测试函数。对目标的每个有限双陪集代表 $p$，取有限多项式族 $Q_{p,i}$，其向量张成空间包含 $v_0$ 的所有目标实群平移。

固定 $x$。对源的快速衰减、主层 $N$ 右不变自守函数 $\psi$，令 [主层上的快速衰减自守函数](/proof/notes?file=src%2FLib%2FWeil%2FLift%2FStaircase.lean#l53-rapidoflevel)

$$
K_x(\psi)=\int\psi(x(h,1))\,m(h)\,dh,\qquad
L_{p,i}(\psi)=\int_{[S]}\psi(g)\theta_{c,b}^{S,T}[1_{J_e},Q_{p,i}](g,(1,p))\,dg .
$$

只需证每个落在所有 $\ker L_{p,i}$ 的 $\psi$ 也在 $\ker K_x$。因为联合求值 $\psi\mapsto(L_{p,i}(\psi))$ 落入一个有限维坐标空间，核包含意味着 $K_x$ 在其像上定义线性泛函。将该泛函延伸到整个坐标空间，就得到独立于 $\psi$ 的系数 $a_{p,i}$。 [Lean 源码 · 将所求线性组合归结到有限泛函的共同核](/?file=src%2FLib%2FWeil%2FFock%2FReproducingFormula.lean&view=source&end=112#L100)

现在假设全部 $L_{p,i}(\psi)=0$。考虑 $v_0$ 和单点有限测试函数产生的 theta 提升。任一目标阿代尔点分解为有理点、有限双陪集代表 $p$、主层中的有限右因子以及一个纯无穷元。提升左有理不变，故可去掉第一因子。模 $\mathfrak m$ 时主层元化为单位，有限角色在其行列式处取 $1$，因此有限测试函数保持。无穷元将 $v_0$ 改成 $\Omega_{\gamma',0}(1,y)v_0$。在代表 $p$ 的求值对该无穷数据线性，且按假设此向量属于 $v_{Q_{p,i}}$ 的张成空间。因此该点的提升值为零。目标点任意，故整个提升为零。 [数学证明 · 穿过数据积分的纯目标无穷作用](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FPairReal.lean#l106-pairweil_integrated_right) · [引用引理 · 整有限酉群的模层作用](/proof/notes?file=src%2FLib%2FWeil%2FDualPair%2FTwoLineTerms.lean#l67-pairweil_moddatum_kf) · [Lean 源码 · 分解目标点，用张成假设证明全提升消失](/?file=src%2FLib%2FWeil%2FFock%2FReproducingFormula.lean&view=source&end=123#L113)

单点的支持矩阵有左逆 $J_e^{\mathsf T}$，且单点函数质量非零。由非平凡模和角色条件，可应用 sharp datum 判据。大秩消失定理遂给出，以 $k(h)=\langle v_0,\Omega_{\gamma',\gamma}(h,1)v_0\rangle$ 为核的实卷积为零，只需核可积。由 $v_0$ 的全纯性，$k$ 是权重 $u$ 的全纯系数。酉性给出 $k(h^{-1})=\overline{k(h)}$，故全纯主子式的唯一性公式给出 $k(h)=k(1)m(h)$。这里 $k(1)=\langle v_0,v_0\rangle>0$，而 $m$ 已假定可积。于是实卷积确实为零，约去 $k(1)$ 得 $K_x(\psi)=0$。这完成共同核包含，并得到 $K_x=\sum_{p,i}a_{p,i}L_{p,i}$。 [数学证明 · 模层有限数据的 sharp 判据](/proof/notes?file=src%2FLib%2FSiegelWeil%2FRallisInner%2FSharpData.lean#l451-issharp_moddatum) · [数学证明 · 零 theta 提升推出实卷积为零](/proof/notes?file=src%2FLib%2FWeil%2FCompactLift%2FRallisFormula.lean#l236-realconv_eq_zero_of_lift_eq_zero) · [数学证明 · 全纯系数等于单位值乘主子式](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FHolomorphic%2FHolomorphicMinor.lean#l67-isholofweighteq_holminorspi_mul) · [Lean 源码 · 验证核的可积性并消去非零平方范数](/?file=src%2FLib%2FWeil%2FFock%2FReproducingFormula.lean&view=source&end=129#L124)

[Lean 源码](/?file=src%2FLib%2FWeil%2FFock%2FReproducingFormula.lean&view=source&end=129#L100)
