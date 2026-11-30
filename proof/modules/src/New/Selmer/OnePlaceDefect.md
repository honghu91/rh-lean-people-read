# 一个局部位点对 Selmer 长度的贡献

### L15 block_defect_le_at_place

固定 $\ell$ 上的一个完备化。在足够大的系数环 $O$ 上，考虑一个秩 $r$ 的行块和 $0\le c<t$ 的 Tate 线块，线块的跳跃各为 $c$。测试类的允许跳跃来自这些块。对待估块 $L_c$ 取 Tate 对偶 $L_c^\vee(1)$，其跳跃由 $u\mapsto-u-1$ 给出。记 $x=1$ 对行块，$x=D.t$ 对线块。要证明该块的晶体缺陷对归一化长度的贡献至多

$$
[G_\ell:j(\Gamma)]\,\operatorname{rank}_O(L_c)\,\frac{\operatorname{loss}(D,\ell)}{x}.
$$

[Lean 源码 · 命题和量词](/?file=src%2FNew%2FSelmer%2FOnePlaceDefect.lean&view=source&end=23#L9)

先固定完备化的 Kummer 图卡，记剩余度为 $f$。扩大 $O$ 使它含 $\ell^f-1$ 阶本原根 $\zeta$，从而能用 $\gamma(\zeta)$ 标记系数嵌入。行类型的低跳跃有 $D.h_2/2\le |u|\le D.h_2^2$，其余来自某个第 $i$ 步的大权重，偏差由 $D.t$ 控制。将行块和线块合并，再加入对偶的平移 $-1$，分别得到符号相反的窗口。公共低窗半径取 $D.h_2^2+1$，远窗宽度取 $4D.t$，起点由厚薄位置的 $D.b_1,D.b_2$ 加同一个位移得到。 [Lean 源码 · 从行型读出跳跃窗口](/?file=src%2FNew%2FSelmer%2FOnePlaceDefect.lean&view=source&end=37#L24)

**温和惯性位点。** 此时 $\ell=D.g(n)$，由 $\ell\equiv1\bmod N_1d$，整个 $G_\ell$ 固定 $N_1d$ 次单位根，因而固定 $E$ 的像，完备化群的像是整个 $G_\ell$。复嵌入始终读到同一个 CM 符号。测试类的温和多项式来自假设，其度数至多 $(D.r+D.t)D.r$，待估对偶使用逆惯性谓词。数据的大小条件保证温和指数定理的全部窗口条件。用该指数的 $\ell$ 幂消去杯积，归一化长度引理再乘块的秩。由于 $\ell$ 是指定素数之一，$v_\ell(D.gProd)\ge1$，局部预算中 $D.b_1v_\ell(D.gProd)$ 吸收这项指数，即使除以 $x\le D.t$ 仍足够。 [Lean 源码 · 温和惯性分支](/?file=src%2FNew%2FSelmer%2FOnePlaceDefect.lean&view=source&end=46#L37) · [温和惯性指数的证明](/proof/notes?file=src%2FNew%2FLift%2FExponentTheorems.lean#l107-lifttame_types_exponent)

**晶体位点的字母。** 两个系数标签相同，或相差一个 Frobenius 幂时，比较标签的等式决定相对 Galois 元素在单位根上的圆分作用。若 $\ell\nmid N_1d$，惯性固定 $E$ 的像，图卡无分歧。若两个系数标签相同，则相对 Galois 元素固定图卡系数和 $\theta(z)$，落在同一完备化子群，所以它们读出的复嵌入相同。厚薄和符号都可按字母定义。此处 $\ell\ge7$ 由导子含小素数得到。若 $\ell\mid N_1d$，则数据给 $\ell\le D.kD.t$，且所有大跳跃位点有相同的 CM 符号。晶体缺陷引理在小素数情形会扩张低窗容纳小跳跃位点，故只须在大跳跃字母上匹配原符号。 [Lean 源码 · 字母上的厚薄和符号](/?file=src%2FNew%2FSelmer%2FOnePlaceDefect.lean&view=source&end=70#L47) · [大跳跃位点的符号](/proof/notes?file=src%2FNew%2FSelmer%2FThickSpacing.lean#l64-cmsign_eq_of_thick)

固定图卡 Frobenius 后，比较相差若干次幂的标签，可把它们在导子的素于 $\ell$ 部分上的作用写成相应的 $\ell$ 次幂。数据尺度使所用两段合起来至多 $27s$ 步。于是中间位点引理排除三个相近大跳跃位置，满足晶体缺陷引理的间隔假设。 [Lean 源码 · 排除三连大跳跃](/?file=src%2FNew%2FSelmer%2FOnePlaceDefect.lean&view=source&end=78#L71) · [间隔引理的证明](/proof/notes?file=src%2FNew%2FSelmer%2FThickSpacing.lean#l45-not_thick_of_short_arc)

**晶体位点的长度。** 应用晶体缺陷引理，取 $Q=D.kD.t$、$h=D.h_2$。行块对偶的负跳跃离零有行类型所要求的间隔，且对每个嵌入，低窗中的重数至多 $\lfloor rD.m/D.k\rfloor$。这是将 $u\mapsto-u-1$ 的低窗计数放宽到原行型的 $2D.h_2^2$ 窗口得出的。线块对偶的唯一跳跃为 $-c-1$，直接落在无缺陷条件的低负窗内。一般公式中的 $\mu$ 可取 $\lfloor\operatorname{rank}_O(L_c)D.m/(D.kx)\rfloor$。把 $Q$、$\mu$ 的值和 $x\le D.t$ 代入长度界，$\lambda_{\mathrm{loss}}$ 项由 $\operatorname{rank}_O(L_c)\operatorname{loss}(D,\ell)/x$ 吸收。乘完备化指数即得到所需上界。 [Lean 源码 · 应用晶体缺陷估计](/?file=src%2FNew%2FSelmer%2FOnePlaceDefect.lean&view=source&end=84#L57) · [晶体缺陷的三种估计](/proof/notes?file=src%2FNew%2FSelmer%2FCrystallineBound.lean#l17-crystalline_defect_le)

[Lean 源码](/?file=src%2FNew%2FSelmer%2FOnePlaceDefect.lean&view=source&end=84#L15)
