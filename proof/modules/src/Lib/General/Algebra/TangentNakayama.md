# 切向量形式的 Nakayama 引理

### L10 exists_mem_colon_of_tangent

设 $J=\ker x$、$M=J/I$、$\mathfrak p=\ker o$。$J$ 是有限生成理想，源码用 `ker_fG_of_surjective`。也可从 $S$ 的一组有限 $V$-代数生成元 $a_i$ 看出，$a_i-\iota(x(a_i))$ 生成 $J$，其中 $\iota:V\to S$ 是结构映射。故 $M$ 是有限生成 $S$-模，并且 $\operatorname{Ann}_S(M)=I:J$。

反设所有 $b\in I:J$ 都落在 $\mathfrak p$。由有限模的支撑判别，$\mathfrak p$ 在 $M$ 的支撑中。由剩余域张量判别，$M\otimes_S\kappa(\mathfrak p)$ 非零，进一步向域 $k$ 扩标量后仍非零。取此 $k$-向量空间的非零线性泛函，对应一个非零 $S$-线性映射 $\lambda:M\to k$，$k$ 上的 $S$-作用经 $o$。

令 $d(s)=\lambda(s-\iota(x(s))\bmod I)$。展开 $st-\iota(x(st))$，再用 $o(\iota(x(s)))=o(s)$，得到 $d(st)=o(s)d(t)+o(t)d(s)$。此外 $d$ 可加并在 $V$ 上为零。于是 $w(s)=o(s)+\varepsilon d(s)$ 是 $V$-代数映射，第一分量为 $o$。因为 $I\subseteq J$ 且 $\lambda$ 定义在 $J/I$ 上，$w$ 消去 $I$。假设迫使 $d$ 恒为零。对 $s\in J$，有 $d(s)=\lambda(s\bmod I)$，这些类遍历 $M$，与 $\lambda\ne0$ 矛盾。故存在所求 $b$。 [Lean 源码](/?file=src%2FLib%2FGeneral%2FAlgebra%2FTangentNakayama.lean&view=source&end=25#L10)
