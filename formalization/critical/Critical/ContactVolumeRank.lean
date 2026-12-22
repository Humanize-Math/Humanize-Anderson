import Critical.ContactEighthState
import Critical.AlarmTransport
import Critical.AlarmEndCumulant

/-! The heat left after reserving the isotropic sixteenth-time
factor is self-adjoint and contracts both L∞ and L¹. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Stay Stay.Source
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 470000

open Shield.Alarm.Mass

namespace HeatBudget

variable {I : Type} [Fintype I] (v : I → Coordinates 4)
    {t : ℝ} (ht : 0 ≤ t)

def rate (k : Grid 4) :=
  1 + ∑ i, (∑ j, periodicFrequency 1 k j * v i j)^2

theorem scalar_bound (ht : 0 ≤ t) (k : Grid 4) :
    ‖(freeHeatSymbol t (rate v k) : ℂ)‖ ≤ 1 := by
  have hp : 0 ≤ rate v k := by unfold rate; positivity
  rw [Complex.norm_real,freeHeatSymbol,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hp)

def propagate (ht : 0 ≤ t) : UnitTorusOperator :=
  torusFourierMultiplier _ zero_le_one (scalar_bound v ht)

theorem symbol (f : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (propagate v ht f) k =
      (freeHeatSymbol t (rate v k) : ℂ) * (torusOperatorFourierBasis 1).repr f k := by
  rw [propagate,torusFourierMultiplier_repr]

theorem symmetric (f g : UnitTorusL2) :
    ⟪propagate v ht f,g⟫_ℂ = ⟪f,propagate v ht g⟫_ℂ := by
  let e := (torusOperatorFourierBasis 1).repr
  rw [← e.inner_map_map (propagate v ht f) g,← e.inner_map_map f (propagate v ht g),
    lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  change ⟪e (propagate v ht f) k,e g k⟫_ℂ = ⟪e f k,e (propagate v ht g) k⟫_ℂ
  simp only [e,symbol,← smul_eq_mul,inner_smul_right,inner_smul_left,Complex.conj_ofReal]

theorem contraction (f : UnitTorusL2) :
    volumeCost (propagate v ht f) ≤ volumeCost f := by
  obtain ⟨w,hw,he⟩ := volumeCost_phase (propagate v ht f)
  have hc : propagate v ht w ∈ supBall 1 :=
    rank_contraction t ht v zero_le_one hw (symbol v ht w)
  rw [← he,← symmetric]
  exact (Complex.re_le_norm _).trans (volumeCost_pair hc f)

end HeatBudget
end Critical.Trajectory.FirstContact.Contact
