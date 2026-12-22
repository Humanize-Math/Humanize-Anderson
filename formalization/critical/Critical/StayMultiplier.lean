import Critical.TensorMatrix

/-! At the first contact R = s/g. The heat time is S/g² and only
the Green multiplier is divided by S = s². -/
noncomputable section
namespace Critical.Stay
open PAM4D FixedMass Modes

def greenSymbol (G : KineticMatrix) (S g : ℝ) (k : Grid 4) :=
  cutoffGreenSymbol (S/g^2) (matrixSymbol G k) / S

def heatSymbol (G : KineticMatrix) (S g : ℝ) (k : Grid 4) :=
  freeHeatSymbol (S/g^2) (matrixSymbol G k)

end Critical.Stay
