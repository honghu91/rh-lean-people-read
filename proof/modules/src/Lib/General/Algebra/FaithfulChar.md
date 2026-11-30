# 有限域代数闭包的忠实复乘法字符

### L9 faithfulChar_injective

设 $k$ 为有限域，特征为素数 $p$。在 $\bar k$ 的 Witt 向量环中，Teichmüller 提升 $x\mapsto[x]$ 保乘法，其首个 Witt 坐标就是 $x$，因而单射。该 Witt 向量环是整环，且含有 $p$ 进整数，所以特征为零。每个 $x\in\bar k$ 都属于有限扩域。若 $x\ne0$，它有有限乘法阶，故 $[x]$ 也是单位根，并满足整系数首一方程。$x=0$ 的像同样整。因此提升落在 $\mathbb Z$ 在该特征零环的整闭包内。

将这个整代数嵌入 $\mathbb C$。代数闭性给出延拓整数嵌入的同态，且它是单射。确实，非零整元素的最小多项式有非零常数项，清除分母后得到一条常数项为非零整数的关系，所以该元素不能映成零。复合 Teichmüller 提升与此嵌入，得到单射乘法字符。于是 $\mathrm{faithfulChar}$ 定义中的选择条件可实现，所选字符忠实。[Lean 源码 · 通过 Witt 向量构造](/?file=src%2FLib%2FGeneral%2FAlgebra%2FFaithfulChar.lean&view=source&end=19#L9)
