# 离散系列系数的光滑延拓

### L16 HCParam.dsCoeffSmooth

矩阵函数 $\psi_\lambda$ 在每个酉矩阵处解析，故解析性成立的开集覆盖酉群。对酉群的闭嵌入取从属于该开覆盖的光滑单位分解。将各光滑权乘相应开集上的 $\psi_\lambda$ 再求局部有限和，得到定义在矩阵空间上的光滑函数。各权在酉群上和为 $1$，所以它在那里限制为 $\psi_\lambda$。这给所需的群上光滑函数。 [系数在群上每点解析](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean#l42-hcparamanalyticat_dscoeff) · [Lean 源码 · 用光滑单位分解构造全局延拓](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiSmooth.lean&view=source&end=21#L14)

### L23 continuous_dsCoeff

群上光滑函数连续，故 $\psi_\lambda$ 在酉群上连续。再与题设给出的连续群值函数复合，得所求连续性。 [光滑函数限制的连续性](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean#l83-smoothucontinuous) · [Lean 源码 · 连续函数复合](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiSmooth.lean&view=source&end=24#L23)
