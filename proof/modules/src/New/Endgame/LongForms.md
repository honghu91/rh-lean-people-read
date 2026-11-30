# 从扭转体积比到共体积界

仍固定可用数据 $D$。记 $D_0=\dim_{\mathbb C}\mathcal R$、$H=D.\mathrm{mainHeight}$，$\ell=D.\mathrm{logB}\cdot D.\mathrm{budget}$。令 $\mathfrak z(\vartheta)=\det(\Theta_\vartheta^*\Theta_\vartheta)$。在 $p$ 进嵌入 $\iota$ 处选合适扭转 $\vartheta_\iota$，记 $Q_\iota=\mathfrak z(\vartheta_\iota)/\mathfrak z(1)$。 [提升链体积的定义](/proof/notes?file=src%2FNew%2FRows%2FRowVolume.lean#l27-data%CE%B8 "从这组定义或引理的第一条中文小节开始") · [扭转的前提](/proof/notes?file=src%2FNew%2FSelmer%2FFitTwists.lean#l250-datab%E2%82%80 "从这组定义或引理的第一条中文小节开始")

## 两个高度不等式

### L19 Data.heightLe_volume_ratio_sq

对合适扭转族，$\operatorname{HeightLe}(2D_0(2\ell-H),Q^{-2})$。证明将链的体积写成归一化因子和 $m$ 个单步体积的乘积，把 $m$ 个逆比的高度相加。这一步使用 $mkB_0=\mathcal B$ 与 $mk\mathscr U=H$，保留主项 $-D_0H$。再对逆比取平方，并加上归一化因子的高度。 [单步逆比推导](/proof/grh#单次提升的逆体积比) · [提升链相乘与取平方](/proof/grh#提升链的逆平方体积比) · [Lean 源码 · 累加单步上界与归一化](/?file=src%2FNew%2FEndgame%2FLongForms.lean&view=source&end=32#L16)

### L39 Data.heightLe_volume_rows

设 $y$ 为含 $n\ge(1-4/b^2)D_0$ 个独立行向量的族，指数至多为 $\delta$，未扭转提升的平方共体积在每个共轭下至多为 $e^V$。则 $\operatorname{HeightLe}(V+2\delta+D_0 b,Q)$。

**证明。** 以 $D_0-n$ 个粗行补全一组基。把未扭转的 Gram 行列式作为高度的共同辅助数，复端用 Fischer 与混合 Gram 界。有限位点用分别适用于嵌入和其共轭的两套重组矩阵；两套行列式的下界一起给出 $2\delta$。乘回粗行的修正因子后，补基的高度代价至多为 $(D_0-n)b^3/4\le D_0b$。 [两侧 Gram 行列式与补基预算](/proof/grh#正向体积比的-gram-行列式) · [Lean 源码 · 使用粗行和一次行列式引理](/?file=src%2FNew%2FEndgame%2FLongForms.lean&view=source&end=58#L36)

## 共体积两端

### L63 Data.integral_forms_long

在上条关于 $y,n,V,\delta$ 的前提下，先由扭转存在性选择合适扭转族。提升链的单射性保证所有 $\mathfrak z$ 非零。对 $Q^2Q^{-2}=1$ 叠加两个高度上界，利用常量 $1$ 的高度非负性得

$$
0\le2(V+2\delta+D_0b)+2D_0(2\ell-H).
$$

整理并用 $b\le\ell$，得 $D_0(H-3\ell)\le V+2\delta$。 [Lean 源码 · 选择扭转、相消及尺度界](/?file=src%2FNew%2FEndgame%2FLongForms.lean&view=source&end=71#L60) · [常量高度与乘积公式](/proof/grh#用乘积公式取得下界)

### L78 Data.exists_family_covolumeSq_le

由短形式和足够多平移的结论，取短列张成集 $S$ 和有限集 $J$。因为公共缩放 $q$ 非零，且 $S$ 张成分歧列，从 $\{B_s\phi:s\in J,\ \phi\in S\}$ 可选出其张成空间的一组基。向量数 $n$ 至少为 $(1-4/b^2)D_0$，该族的指数见证可取 $\delta\le |J|\,d_{\mathcal C}\mathcal B\le5D_0\log(1+b^2)\mathcal B$。逐个向量的提升平方范数至多为 $e^{H-mr+\ell}$。Hadamard 不等式将平方共体积界为这些平方范数的乘积，至多为 $e^{n(H-mr+\ell)}$。 [Lean 源码 · 按张成维数选基并应用 Hadamard 界](/?file=src%2FNew%2FEndgame%2FLongForms.lean&view=source&end=92#L75) · [短形式与平移的推导](/proof/notes?file=src%2FNew%2FEndgame%2FShortAndEnough.lean)
