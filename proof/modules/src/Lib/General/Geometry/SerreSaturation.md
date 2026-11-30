# 齐次形式的饱和与高次线束截面

### L17 eventually_mem_formSpan_of_mul_pow

设 $k$ 为 Noetherian 环，$F$ 为交换 $k$ 代数，$x_i$ 是 $F$ 中有限族元素，且 $x_r=1$。令 $T_n$ 为 $x_i$ 的 $n$ 次齐次形式的取值子模。乘 $x_j$ 把 $T_n$ 送入 $T_{n+1}$。把多项式的第 $i$ 个变量代成 $Zx_i$，得到同态 $\phi$。对每个 $c$，令 $I_c$ 为满足下列条件的多项式 $P$ 的集合。若 $a_n=[Z^n]\phi(P)$，则对每个 $n,i$ 有 $a_n x_i\in T_n$，且 $n>c$ 时有 $a_n\in T_{n-1}$。这些集合是理想。加法、零及系数标量的封闭性逐项检验。乘第 $j$ 个变量把第 $n$ 项移到第 $n+1$ 项并乘 $x_j$。新的第一条件由 $a_n x_j\in T_n$ 再乘 $x_i$ 得到，第二条件直接由 $a_n x_j\in T_n$ 得到。对一般乘数，用多项式的加法和乘变量归纳。$I_c$ 随 $c$ 递增。由有限变量多项式环的 Noetherian 性，该链从某个 $c$ 起稳定。

固定 $D\ge c$，设每个 $i$ 都有指数 $N_i$ 使 $f x_i^{N_i}\in T_{D+N_i}$。对有限族指数按逐坐标减小的良基序归纳，允许 $D,f$ 随归纳改变。先证 $f x_j\in T_{D+1}$。若 $N_j=0$，由假设 $f\in T_D$，再乘 $x_j$。若 $N_j>0$，对 $f x_j$ 和次数 $D+1$ 用归纳假设。第 $j$ 个指数减一时仍用原来的乘积 $f x_j^{N_j}$，其余指数不变，在原有见证上多乘一个 $x_j$，所以都满足新次数要求。

因为 $x_r=1$，有 $f\in T_{D+1}$，取对应的 $D+1$ 次齐次多项式 $P$。齐次性给 $\phi(P)=fZ^{D+1}$。刚证明的 $f x_i\in T_{D+1}$ 使 $P\in I_{D+1}$，因为第二条件在 $D+1$ 次上没有额外要求。由稳定性 $P\in I_c$，在 $D+1>c$ 应用第二条件即得 $f\in T_D$。 [齐次多项式的像就是对应次数的形式子模](/proof/notes?file=src%2FLib%2FShimura%2FThetaNormality%2FNormalGeneration.lean#l91-map_homogeneoussubmodule_eq_formspan) · [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FSerreSaturation.lean&view=source&end=36#L17)

### L41 eventually_span_coordSection

设 $A$ 是域 $F$ 上的整概形，$N$ 给出射影嵌入，$p:A'\to A$ 为沿到 Noetherian 环 $k$ 的基变换投影。因 $F$ 是域，该基变换平坦。取 $A$ 的泛点 $\zeta$，将泛点态射拉回为 $\xi:\operatorname{Spec}B\to A'$。泛点态射概形论支配且拟紧，这些性质经平坦基变换保留。选包含 $\zeta$ 的坐标图 $i$，于是 $\xi$ 也落在拉回后的图 $i$。用该图中的值将 $H^0((p^*N)^m)$ 映到 $B$。此映射 $k$ 线性且单射。若截面在 $\xi$ 处的图坐标为零，则在 $\xi$ 经过的所有图上均为零，因为图间过渡函数保持零。经过进一步拉回，这些值仍为零。由概形论支配性对应的函数外延性，各图截面都为零。

设 $x_j$ 为 $p^*N$ 的过渡函数 $i\to j$ 在 $\xi$ 的值。$x_i=1$，而 $m$ 次坐标截面对应 $x_j$ 的 $m$ 次单项式。取满足 L17 的充分大的 $m$。给定任意全局截面在图 $i$ 的值 $f$，若 $N$ 的相应过渡值在泛点域上非单位，它就是零，故 $x_j=0$，指数可取 $1$。否则 $x_j$ 是单位，于是 $\xi$ 也落在图 $j$。射影嵌入的仿射图性质（`exists_affine_chart`）将截面在图 $j$ 的值写为 $P(y)$，其中 $y_l$ 是图 $j$ 的坐标，$y_j=1$。过渡律给 $f=x_j^m P(y)$、$x_l=x_j y_l$。以第 $j$ 个变量把 $P$ 齐次化到次数 $m+e$，这里取 $e=\deg P$ 作为指数。所得齐次式在 $y$ 处等于 $P(y)$，在 $x$ 处等于 $x_j^{m+e}P(y)=f x_j^e$。各 $j$ 都满足 L17，故 $f\in T_m$。把其单项式表示换成坐标截面的线性组合，再用求值单射即可。 [射影嵌入的仿射坐标图](/proof/notes?file=src%2FLib%2FGeneral%2FGeometry%2FTensorPowers.lean#l44-linebundleisprojembeddingexists_affine_chart) · [Lean 源码](/?file=src%2FLib%2FGeneral%2FGeometry%2FSerreSaturation.lean&view=source&end=67#L41)
