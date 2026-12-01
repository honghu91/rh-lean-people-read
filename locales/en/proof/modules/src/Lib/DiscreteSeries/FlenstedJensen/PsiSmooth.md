# Smooth extension of the discrete-series coefficient

### L16 HCParam.dsCoeffSmooth

The matrix function $\psi_\lambda$ is analytic at each matrix of the group, so its open locus of analyticity covers the group. For the closed embedding of the group in matrix space, choose a smooth partition of unity subordinate to this cover. Multiply each partition function by $\psi_\lambda$ on the corresponding open set and take their locally finite sum to obtain a smooth function on matrix space. On the group the partition functions sum to $1$, so the restriction is $\psi_\lambda$. This gives the required smooth function on the group. [Analyticity of the coefficient at points of the group](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FFlenstedJensenInvariance.lean#l42-hcparamanalyticat_dscoeff) · [Lean source · Global extension by a smooth partition of unity](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiSmooth.lean&view=source&end=21#L14)

### L23 continuous_dsCoeff

The restriction of the smooth function to the group is continuous, so $\psi_\lambda$ is continuous there. Composing with the given continuous map into the group gives the desired continuity. [Continuity of a smooth function restricted to the group](/proof/notes?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FRightDerivatives.lean#l83-smoothucontinuous) · [Lean source · Composition of continuous functions](/?file=src%2FLib%2FDiscreteSeries%2FFlenstedJensen%2FPsiSmooth.lean&view=source&end=24#L23)
