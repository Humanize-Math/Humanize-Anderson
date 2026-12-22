import Critical.ContactQuarterTail
import Critical.JointOffPolar

/-! The inverse in the retained medium is exactly the reached inverse. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis Shield Shield.Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 370000

variable {Ω : Type*} [MeasurableSpace Ω] {δ w : ℝ} {G : KineticMatrix}
  (hG : matrixCube G (1/8)) (y : Contact Ω δ)
  (ha : y.a = matrixHeat G hG) (ht : y.S = w^2) (ω : Ω)

theorem local_operator : Local.op y.a (y.b.A ω) y.S = y.T ω := by
  have he : Screen.corr y.a y.S = y.a.L y.s := by
    rw [S,HeatSymbol.time,Screen.corr_radius y.a (Real.exp_pos _),Real.log_exp,neg_neg]
  ext u : 1
  rw [Local.op_apply,he,T,HeatSymbol.screened_apply]

theorem local_lower : Screen.Lower y.a (Screen.form (y.b.A ω)) y.S δ := by
  intro u
  rw [level_eq,y.local_operator ω,Screen.mass,div_mul_eq_mul_div,div_le_iff₀ y.positive,
    mul_comm _ y.S]
  exact y.gap ω u

include ha in
theorem principal_eq :
    (matrixKinetic G hG).D + (y.b.V ω).toLinearMap.comp UnitTorusDomain.subtype = y.b.A ω := by
  rw [matrixKinetic_eq_heat,← ha,← y.principal]
  rfl

def medium (ha : y.a = matrixHeat G hG) (ht : y.S = w^2) :
    Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) δ where
  U := y.b.V ω
  symm := y.b.symm ω
  step := {
    pos := ht ▸ y.positive
    lower := by
      rw [y.principal_eq hG ha ω,← ha,← ht]
      exact y.local_lower ω
    symm := by
      rw [y.principal_eq hG ha ω]
      exact y.b.symmetric ω
    R := y.G ω
    eqn := by
      rw [y.principal_eq hG ha ω,← ha,← ht,y.local_operator]
      exact y.inverse ω
  }

end Critical.Trajectory.FirstContact.Contact
