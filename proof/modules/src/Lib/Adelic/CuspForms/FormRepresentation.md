# 定号酉群形式的酉性与层空间的有限维性

设 $V$ 为处处正定的酉空间，$\kappa$ 为给定权。记 $\Gamma$ 为有理酉群在有限阿代尔群 $G_f$ 中的像，$K_0$ 为标准紧开子群。

### L17 Space.exists_isUnitary_formTranslation

令 $B_0$ 为权空间上正定的 Weyl Gram 配对。无穷位的紧酉群作用保持 $B_0$，故有理权作用也保持它。由此构造形式间的配对

$$
B(\phi,\psi)=\int_{\Gamma\backslash G_f} B_0(\phi(g),\psi(g))\,dg ,
$$

其中用类积分并按 $K_0$ 归一化。点值配对左 $\Gamma$ 不变，且被两形式右稳定子交固定，所以类积分适用。右平移不变性给 $B(R(a)\phi,R(a)\psi)=B(\phi,\psi)$。 [Weyl Gram 配对的不变性](/proof/notes?file=src%2FLib%2FGLn%2FSchurModule%2FWeightRepBasic.lean#l111-gramform_conjweylrep) · [形式配对与右平移](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FSmoothFormPairing.lean#l47-pairing_mem_smoothinvariants "从这组定义或引理的第一条中文小节开始")

若 $\phi\ne0$，则 $B_0(\phi(g),\phi(g))\ge0$ 对所有 $g$ 成立，并在某个 $g$ 严格为正。取一个包含在 $K_0$ 内、固定此点值函数的开子群 $J$，例如其右稳定子与 $K_0$ 的交。类积分为 $J$ 层类和乘以正因子 $[K_0:J]^{-1}$。在包含此 $g$ 的双陪集，代表元给出同一正值，所以加权类和严格为正。于是 $B$ 正定且右平移为酉。 [类积分化为有限层类和](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l158-classintegral_eq_of_le) · [类和严格为正的判据](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l138-classsum_pos)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FFormRepresentation.lean&view=source&end=24#L17)

### L29 Space.finite_formTranslation_levelSpace

设 $K\le G_f$ 开，$\chi$ 为 $K$ 的复特征。令 $J=K\cap K_0$。$J$ 是 $K_0$ 的开子群，有限型条件从 $K_0$ 传到 $J$。每个在 $K$ 下按 $\chi$ 变换的形式，在 $J$ 下也按 $\chi|_J$ 变换，故原层空间包含在 $J$ 层的相应子空间中。在 $J$ 层，形式由有限多个双陪集代表上的值决定，因此该层空间线性嵌入有限多个权空间的直积而为有限维。其子空间亦为有限维。 [有限型下传到开子层](/proof/notes?file=src%2FLib%2FAdelic%2FHecke%2FClassMean.lean#l99-hasfinitetypeof_le) · [有限型层空间的有限维性](/proof/notes?file=src%2FLib%2FAdelic%2FCuspForms%2FDeltaForms.lean#l131-finite_levelspace_smoothformrep)

[Lean 源码](/?file=src%2FLib%2FAdelic%2FCuspForms%2FFormRepresentation.lean&view=source&end=32#L29)
