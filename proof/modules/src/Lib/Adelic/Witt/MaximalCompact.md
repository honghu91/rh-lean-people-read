# 酉群的块嵌入与阿代尔紧子群

### L14 U.inl

将 $a\in U(\operatorname{diag}\varepsilon)$ 映到 $\operatorname{diag}(a,I)$。直和的符号矩阵等于 $\operatorname{diag}(\operatorname{diag}\varepsilon,\operatorname{diag}\eta)$，所以保型等式按两个块分别成立，矩阵乘法律也按两块成立，给出到直和酉群的同态。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FWitt%2FMaximalCompact.lean&view=source&end=15#L14)

### L21 maxCompact

在每个无穷处取保持符号型、同时为通常酉矩阵的子群，在有限处取整子群 $K_f$。用这些因子的直积定义 $K_\infty K_f$。 [Lean 源码](/?file=src%2FLib%2FAdelic%2FWitt%2FMaximalCompact.lean&view=source#L21)

### L25 isCompact_maxCompact

每个无穷因子是通常酉群中由保持符号型的闭条件切出的闭子群，所以紧。其积紧，有限阿代尔整子群 $K_f$ 也紧，于是这两个紧集的乘积紧。  [无穷处紧性](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRepresentationDefs.lean#l53-maxcompactu "从这组定义或引理的第一条中文小节开始") ·  [有限整子群紧性](/proof/notes?file=src%2FLib%2FAdelic%2FUnitary%2FSpaceDefs.lean#l195-iscompact_kf) [Lean 源码](/?file=src%2FLib%2FAdelic%2FWitt%2FMaximalCompact.lean&view=source&end=26#L25)
