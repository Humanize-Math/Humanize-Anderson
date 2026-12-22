import Critical.BornContact

/-! The exact operator error of a screened contact, with every
realized addition included in the bare operator. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance bornIdentityFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open RealAxis RealAxis.HeatSymbol
variable {δ : ℝ} (y : Contact Ω δ)

def sourceError (g c : ℝ) (z : Ω) : UnitTorusOperator :=
  Born.correction (y.a.shortGreen y.s) (y.bare z) (freeNoise φ W i g z) (massDrift c)

def quarticError (z : Ω) : UnitTorusOperator :=
  y.twice z * y.G z * y.twice z

def remainder (g c : ℝ) (z : Ω) : UnitTorusOperator :=
  sourceError φ W i y g c z + quarticError y z

theorem remainder_pair (g c : ℝ) (u v : UnitTorusL2) (z : Ω) :
    ⟪u,remainder φ W i y g c z v⟫_ℂ =
      ⟪u,sourceError φ W i y g c z v⟫_ℂ + ⟪y.twice z u,y.G z (y.twice z v)⟫_ℂ := by
  rw [remainder,ContinuousLinearMap.add_apply,inner_add_right,quarticError,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,y.twice_symm]

theorem contact_identity (h : matrixCube Q (1/8)) (hy : y.a = matrixHeat Q h)
    (g c : ℝ) (z : Ω) :
    probeValue y.field k z - diagValue φ W i h y.S g (g^2) c k z =
      probeValue (remainder φ W i y g c) k z := by
  have he : Shield.Alarm.Mass.green (matrixHeat Q h) y.S = y.a.shortGreen y.s := by
    rw [← hy,Shield.Alarm.Mass.green,Contact.S,time,Real.sqrt_sq (Real.exp_pos _).le,
      Real.log_exp,neg_neg]
  have hp := poly_probe φ W i k h y.positive g c z
  dsimp only at hp
  rw [he] at hp
  unfold probeValue
  rw [← hp,y.return_pair,remainder_pair]
  rfl

end Critical.Trajectory.FirstContact.Outer
