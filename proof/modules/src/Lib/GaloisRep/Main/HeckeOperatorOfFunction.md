# Hecke 多项式与试验函数算子

### L15 coeff_heckePoly

`heckePoly` 中第 $i$ 项的次数是 $N-i$，其中 $0\le i\le N$。求第 $j$ 个系数时，若 $j>N$，所有项均为零。若 $j\le N$，仅 $i=N-j$ 有贡献，代入该项系数得 $\bigl((-1)^{N-j}q^{\binom{N-j}{2}}\bigr)t_{N-j}$。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FHeckeOperatorOfFunction.lean&view=source&end=17#L15)

### L19 HasHeckePolyAt.isMonicOfDegree

写 $N=|n|$。给定 Hecke 多项式数据，形式在该处球形，且 $T_{w,0}f=t_0f$。`heckeGL_zero` 将零号算子在球形空间上的作用认作恒等，故 $t_0f=f$。因 $f\ne0$，复标量作用的单射性给出 $t_0=1$。应用 L15，次数 $N$ 的系数为 $1$，次数更高的系数全为零，故首一且次数为 $N$。 [零号 Hecke 算子](/proof/notes?file=src%2FLib%2FWeil%2FUnramified%2FHeckeGL.lean#l195-heckegl_zero) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FHeckeOperatorOfFunction.lean&view=source&end=22#L19)

### L24 Weight.nodup_jumps

令 $v$ 为 $\sigma$ 所在位，记 $u_j=\kappa_2(v)+\sum_{j<h<N}\kappa_1(v,h)+N-1-j$。若 $i<j<N$，后者的求和集包含于前者，且每项非负，而 $N-1-i>N-1-j$，所以 $u_i>u_j$。定义按 $\sigma$ 取 $u_j$ 或 $N-1-u_j$，两种情形都在 $0,\ldots,N-1$ 上单射。对无重复的指标列取像仍无重复。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FHeckeOperatorOfFunction.lean&view=source&end=26#L24)

### L35 leftTranslation

令 $g$ 作用为预合成 $x\mapsto g^{-1}x$。这个操作逐点保持复线性，单位作用为恒等，且 $(gh)^{-1}=h^{-1}g^{-1}$ 恰给出算子乘法顺序，故为左正则表示。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FHeckeOperatorOfFunction.lean&view=source&end=36#L35)

### L40 IsOperatorOf

取群代数元素 $a$ 作见证。要求 $f$ 是 $a$ 沿 $G/K$ 收集同陪集系数所得的函数，并要求每个 $K$-固定向量上的 $T$ 等于 $a$ 在表示中的作用。由此函数在右 $K$-陪集上常值且仅有有限支撑。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FHeckeOperatorOfFunction.lean&view=source#L40)

### L44 indicator_subgroup_mul_left

若 $k\in K$，则 $kg\in K$ 等价于 $g\in K$，正向可左乘 $k^{-1}$，反向由闭乘。因此两处的常数 $1$ 的指示函数相同。 [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FHeckeOperatorOfFunction.lean&view=source&end=45#L44)

### L47 IsOperatorOf.heckeFun_mul

取 $b$ 为 $T$ 的群代数见证。对新的算子取
$$
b'=\left(\sum_{q}F(q_{\mathrm{out}})[a(q_{\mathrm{out}})]\right)b,
$$
其中 $q$ 遍历 `HasFiniteCosets` 给出的有限支撑陪集。将群代数左乘 $[a(q_{\mathrm{out}})]$ 后取陪集函数，得到原函数预合成 $g\mapsto a(q_{\mathrm{out}})^{-1}g$，即 L35 的左平移。故 $b'$ 的陪集函数为题设 $\varphi$。在表示中，群代数乘法变成算子复合，括号内的元素作用正是对应 Hecke 算子。题设给出该算子在层空间上的限制，所以层空间上的作用等于此限制算子与 $T$ 的乘积。 [群代数元素的算子展开](/proof/notes?file=src%2FLib%2FShimura%2FHeckeTower%2FGroupRingOperators.lean#l23-asalgebrahom_eq_sum_support) · [Lean 源码](/?file=src%2FLib%2FGaloisRep%2FMain%2FHeckeOperatorOfFunction.lean&view=source&end=50#L47)
