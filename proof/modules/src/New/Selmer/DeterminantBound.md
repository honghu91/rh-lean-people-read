# 晶体关系与 Gram 行列式

### L22 localChart

对 $E$ 中位于 $\ell$ 上方的素位点 $v$，选诱导出 $v$ 的 $\ell$ 进嵌入。分解群在 $G_\ell$ 内的像就是由此嵌入给出的完备化群，具有开像。把嵌入及该开像作为局部图卡。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FDeterminantBound.lean&view=source&end=26#L22)

### L34 coeffEmb

对 $g\in G_\ell$，系数嵌入将 $O$ 先嵌入 $\overline{\mathbb Q}_\ell$，再作用 $g$，最后进入 $\mathbb C_\ell$。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FDeterminantBound.lean&view=source&end=35#L32)

### L39 ZfAt

把全局矩阵表示 $u$ 限制到选定位点的分解群。该群以限制表示作用于 $O^n$，取其晶体一余循环模记为 $Z_f(v,u)$。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FDeterminantBound.lean&view=source&end=39#L37)

### L43 crysRels

对每个 $\ell$ 上的位点，取对 $Z_f(v,u)$ 恒为零的有限支撑线性关系，经分解群的嵌入把关系看成全局群上的关系。所有位点给出的关系并起来即为 $\operatorname{crysRels}(u)$。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FDeterminantBound.lean&view=source&end=43#L41)

### L47 blockLoss

模 $\ell^M$ 的块损失是满足所有列表示矩阵差关系的扭性余循环模，相对于同时满足上述晶体关系的子模的长度。相对长度取的是两个子模交在前者中的余长度。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FDeterminantBound.lean&view=source&end=48#L45)

### L50 obeying_crysRels

满足关系的并集，当且仅当逐个满足每个位点的关系。对从分解群推进的有限支撑关系求值，等于先把全局函数限制到分解群，再在原关系上求值。因此全局满足模是各局部满足模沿限制映射取原像的交。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FDeterminantBound.lean&view=source&end=52#L50)

### L56 cmSign

若复嵌入 $\sigma$ 是 CM 型在其无穷位点上选出的那个嵌入，置符号为 $1$，否则为 $-1$。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FDeterminantBound.lean&view=source&end=56#L54)

### L59 complexEmbOf

给定 $e:E\hookrightarrow\overline{\mathbb Q}_\ell$，群元素 $g$ 读出的复嵌入为 $\iota_\ell^{-1}\circ g^{-1}\circ e$。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FDeterminantBound.lean&view=source&end=60#L58)

### L64 IsRowType

行型要求 $1\le r\le D.r$、$t\le D.t$。存在统一步号 $j\le D.m$，使每个复嵌入的每个跳跃 $u$ 要么满足 $D.h_2\le2|u|$ 且 $|u|\le D.h_2^2$，要么满足 $|\operatorname{cmSign}(\sigma)u+D.w_j([\sigma])|\le D.t$。对每个嵌入，$|u|\le2D.h_2^2$ 的跳跃数按重数计，乘 $D.k$ 后至多 $rD.m$。一对共轭嵌入的负跳跃总数至多 $r$。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FDeterminantBound.lean&view=source&end=70#L62)

### L74 lambdaLoss

局部数 $v=\lambda_{\rm loss}(h,b,\ell)$ 是下列整数的 $\ell$ 进赋值：

$$
(2b)!\left(\prod_{\max(b-30h^3,0)<j\le b+30h^3}j\right)^{h^3}.
$$

阶乘控制较小整数的赋值，第二项记录 $b$ 附近是否存在 $\ell$ 倍数。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FDeterminantBound.lean&view=source&end=75#L72)

### L78 loss

对数据 $D$，素数 $\ell$ 的归一化预算为

$$
10^6\frac{D.m}{D.k}\Bigl(D.b_1v_\ell(D.gProd)+\lambda_{\rm loss}(D.h_2,D.b_1,\ell)\Bigr).
$$

第一项用于指定温和惯性素数，第二项用于晶体跳跃的局部估计。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FDeterminantBound.lean&view=source&end=79#L77)

### L81 coeffEmb_surjective

$O$ 的任一 $\mathbb Z_\ell$-代数嵌入到 $\mathbb C_\ell$ 都取代数值，因为 $O$ 有限于 $\mathbb Z_\ell$。先将嵌入看成取值于 $\overline{\mathbb Q}_\ell$，再延拓为该代数闭包的 $\mathbb Q_\ell$-自同构。于是原嵌入正是某个 $\operatorname{coeffEmb}(g)$。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FDeterminantBound.lean&view=source&end=85#L81)

### L87 tateTwist_smul

在位点分解群内，全局圆分特征与经局部嵌入读取的圆分特征相同。代入 Tate 线块定义，$c$ 号块的作用就是局部圆分特征的 $-c$ 次幂乘输入。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FDeterminantBound.lean&view=source&end=89#L87)

### L91 IsCompletionGroup.complexEmbOf_eq_iff

$\iota_\ell^{-1}g^{-1}e=\iota_\ell^{-1}(g')^{-1}e$ 等价于 $g(g')^{-1}$ 固定 $e(E)$。固定子群由完备化群的假设识别成 $j(\Gamma)$，得到按陪集判等的条件。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FDeterminantBound.lean&view=source&end=94#L91)

### L98 IsCompletionGroup.index_eq_card_range

按上一命题，$g\mapsto\operatorname{complexEmbOf}(e,g)$ 在陪集上降为一一对应，等价到实际出现的复嵌入。因此其像的基数等于完备化子群的指标。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FDeterminantBound.lean&view=source&end=100#L98)

### L102 sum_complexEmbOf_le

同一复嵌入在 $\iota_\ell$ 下诱导唯一的 $\ell$ 进位点。若它同时出现在两个局部图卡的像中，由 Galois 作用保持 $\ell$ 进范数，它诱导出的两个位点相同。因此这些嵌入集合按位点两两不交。用非负权 $a_\sigma$ 求和，逐位点求和等于并集上的和，并集包含在所有嵌入中，得到所需上界。 [Lean 源码](/?file=src%2FNew%2FSelmer%2FDeterminantBound.lean&view=source&end=106#L102)

### L111 norm_gram_det_le_of_operators

设 $A$ 张成有限维空间 $Z$，$s=\dim Z$，$x_b\in Z$，$j$ 为线性映射，$\eta_a$ 为线性泛函。对每个非零 $p\in A$，假定有算子 $G$，它在每个生成向量 $v$ 上的值是 $j(v)$ 的标量倍，在 $p$ 上的标量乘 $m$ 后经嵌入的范数至少为 $e^{-\gamma}$。另假定 $w\in Z$ 且 $j(w)=Gx_b$ 时，$m\,\iota_\ell(\eta_a(w))$ 为整。现在从 $A$ 取基 $\omega_1,\ldots,\omega_s$，给每个 $\omega_p$ 取相应的 $G_p$，记 $G_p\omega_k=l_{pk}\,j(\omega_k)$，则 $|m\,\iota_\ell(l_{kk})|_\ell\ge e^{-\gamma}$。写 $x_b=\sum_k P_{bk}\omega_k$，则 $w_{pb}=\sum_k P_{bk}l_{pk}\omega_k$ 属于 $Z$ 且满足 $j(w_{pb})=G_p x_b$，所以 $m\,\iota_\ell(\eta_a(w_{pb}))$ 为 $\ell$ 进整数。 [Lean 源码 · 选基及坐标](/?file=src%2FNew%2FSelmer%2FDeterminantBound.lean&view=source&end=120#L108)

对每个 $k$，线性多项式 $d\mapsto \sum_p m\,\iota_\ell(l_{pk})d_p$ 的对角系数范数至少为 $e^{-\gamma}$。用赋值求值引理同时选取整 $d_p$，使每个多项式的值 $\lambda_k$ 都保有至少这个范数。该引理将各多项式分别按最大系数放缩，在无限剩余域中同时避开各非零剩余多项式的零集。于是矩阵

$$
\big(\iota_\ell(\eta_a(\omega_k))\big)_{a,k}
\operatorname{diag}(\lambda_k)
\big(\iota_\ell(P_{bk})\big)_{k,b}
$$

的每个条目为 $\sum_p d_p m\,\iota_\ell(\eta_a(w_{pb}))$，故为整，行列式范数至多 $1$。由行列式乘法性，这个行列式等于 $\prod_k\lambda_k$ 乘去掉中间对角矩阵后所得乘积的行列式。后一个乘积正是 $\big(\iota_\ell(\eta_a(x_b))\big)_{a,b}$。因 $\prod_k|\lambda_k|_\ell\ge e^{-s\gamma}$，Gram 行列式的范数至多 $e^{s\gamma}$。 [同时控制系数的赋值求值引理](/proof/notes?file=src%2FLib%2FCM%2FLocalHeight%2FIsogenyIntegrality.lean#l67-exists_val_coeff_le_val_eval) · [Lean 源码 · 整性与行列式分解](/?file=src%2FNew%2FSelmer%2FDeterminantBound.lean&view=source&end=127#L118)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FDeterminantBound.lean&view=source&end=127#L111)
