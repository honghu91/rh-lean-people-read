# 射影空间点类的 Hodge–Tate 非消失

### L19 projSpace.hodgeTateMap_pointClass_ne_zero

由 `exists_hodgeTateMap_pointClass_line` 取测试范畴上的类 $\eta$。它限制到成对测试时是 $\mathbb P^1$ 原点的权 $1$ Hodge–Tate 像，而且对具有平坦值的源，与 $\eta$ 取外积的映射核为零。下文记 $o_d=[1:0:\cdots:0]$。

先用 `pointClass_eq_of_functions_eq` 证明任意 $k$ 点 $[u_0:\cdots:u_d]$ 与 $o_d$ 同类。若 $u_1,\ldots,u_d$ 全为零，两点本身相等。否则取一个非零的 $u_j$，得到 $k[X]$ 上两点 $[X:u_1:\cdots:u_d]$ 与 $[1:Xu_1:\cdots:Xu_d]$。在 Laurent 环中对第二点以 $X^{-1}$ 代换，按齐次坐标的交叉乘积判据与第一点相等。任意全局函数的两个取值因此满足 $P(X)=Q(X^{-1})$，由 `eq_C_of_toLaurent_eq` 是同一个常数。分别在 $X=u_0$ 和 $X=0$ 求值得原两点的值相等。

接下来固定 $z\in\mathbb P^d(k)$，令 $F=\operatorname{lineProductMap}_{k,d}$。证明 $F^*\mathrm{cl}(o_{d+1})$ 的权 $d+1$ 像为零，当且仅当 $\mathrm{cl}(z)$ 的权 $d$ 像为零。首先用 `exists_diagonal_local_terms` 把对角类沿恒等映射与常值 $z$ 的图拉回，得类 $a$ 满足 $\operatorname{scale}_t(a)=t^d\mathrm{cl}(z)$。这两个映射只有重合点 $z$，重合的对偶数点也是常值点。常值映射的切向量为零，所以 Jacobian 比值矩阵可取 $tI_d$。权 $l$ 的 Hodge–Tate 映射把 $\operatorname{scale}_t$ 化为 $t^l$。比较 $t=1,2$，若权 $l$ 的像非零，可消去该像，得 $2^l=2^d$，因 $k$ 特征零即 $l=d$。

$F$ 的坐标为 $[w_0\sum_i v_i:((w_1-iw_0)v_i)_i]$。在任一局部 $k$ 代数上，纤维 $F(v,w)=o_{d+1}$ 的交叉乘积等式给 $(w_1-iw_0)v_i=0$。由 `exists_eq_single_of_mul_eq_zero`，原像必是 $([e_j],[1:j])$ 的标量延拓。反代各点均在纤维内，这特别适用于域值点和对偶数环值点。故 `exists_diagonal_pointClass` 的重合点公式把拉回写为这些 $d+1$ 个点类之和。用 `IsPointSum.cup_pointClass` 及同维点类相等，每项都是 $\mathrm{cl}(z)$ 与 $\mathrm{cl}(o_1)$ 的外积。用 `hodgeTateMap_cup`，因 $\mathrm{cl}(z)$ 的其他权均为零，只剩指标 $d$ 的项，其二项式系数为 $d+1$，连同点数及可能的符号均可在特征零域上消去。

取测试上的类 $\xi$，其成对限制是 $\mathrm{cl}(z)$ 的权 $d$ 像（`exists_hodgeTateMap_eq`）。外积相容性（`Comparison.pull_cup`）把刚得到的唯一项识别为测试类 $\xi\smile\eta$ 的成对限制，再沿自由群的乘积同构搬运。成对限制单射，故该项为零蕴含 $\xi\smile\eta=0$，进而 $\xi=0$。反向由外积公式直接得零。这就得到所需等价。

对 $d$ 归纳。递推步中若 $o_{d+1}$ 的像为零，则其沿 $F$ 拉回的像为零，等价式与归纳假设矛盾。基步中若 $o_0$ 的像为零，等价式给 $F:\mathbb P^0\times\mathbb P^1\to\mathbb P^1$ 的相应拉回像为零。沿 $w\mapsto(o_0,w)$ 拉回，此映射与 $F$ 复合为恒等，故 $\eta$ 的成对限制为零，从而 $\eta=0$。这时取系数函子的恒等态射作零次类，乘 $\eta$ 必为零，按其零核性恒等态射竟为零。在单指标的 $p$ 进测试上求值，这迫使泛纤维的 $1$ 为零，与 `PadicTest.eq_zero_of_algebraMap_genericRing` 矛盾。 [Lean 源码](/?file=src%2FLib%2FCohomology%2FPointClass%2FProjectivePointClass.lean&view=source&end=66#L19)
