# Hodge–Tate 映射与 Galois 扭转

### L16 hodgeTateMap_galois_twist

因为 $g$ 固定 $E$ 的像，测试的泛纤维底环的恒等映射 $\tau$ 与扭转后的 $E$-结构相容。记 $t$ 为在给定嵌入下等于 $\chi(g^{-1})$ 的标量。对成对测试，先把自由模乘以 $t$，再经 $\tau$ 比较泛纤维，由此在平方零扩张上得到映射 $S$。成对测试的代数是增厚端与平方零端沿泛纤维的纤维积。在前一端用恒等，后一端用 $S$，得到到扭转后的环映射 $T$。固定 $E$ 和 `PadicTest.uniqueLift` 保证它保持 $E$-结构。`thickeningOver.mulMu_twist` 说明增厚端在箭头上出现的因子恰为 $\chi(g^{-1})=t$ 的像，所以这个分量也与平方零端的模缩放相容。由此 $T$ 自然。

展开 `restrictToPairs` 与扭转拉回，沿 $T$ 后取泛纤维，和先取泛纤维再沿 $\tau$ 相同。由拉回与系数变换的交换性，左端就是在成对测试上扭转已限制的 $\xi$。用假设把它写成 Hodge 类与 $h$ 次收缩类的 Yoneda 复合。`pull_twist` 和 $T$ 在平方零端的定义将 Hodge 类的扭转转化为自由模乘 $t$ 再扭转。`contractionPow_galTwist` 则把系数扭转同作用于收缩类的扭转抵消。这样复合中只剩下模缩放。由 `scaleModule_comp_contractionPow`，它把 $h$ 次收缩类乘以 $t^h$。最后用 Yoneda 复合的线性性和限制保持标量，得到右端。 [Lean 源码](/?file=src%2FLib%2FPadicComparison%2FHodgeTate%2FGaloisWeight.lean&view=source&end=47#L16)
