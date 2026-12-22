import Critical.TransitArcLegOuterCross
import Critical.TransitArcMeanBarrier

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 260000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local notation "ν₁" => (volume : Measure UnitTorus)
local notation "I" => Grid 4
local instance arcMeanGapFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcMeanGapSpace : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm.OffBall.Source Tangent.Even
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Q U V : Ω → Op} {r w t A B C γ : ℝ} {a L : Coordinates.Kinetic}
  {x y : UnitTorus} {f : I → ℝ}


variable {hr : 0 < r}


variable {D α β : ℝ} {a' : Coordinates.Kinetic}


open Trajectory.Body Shield.Alarm.Mass Trace Decay.MatrixLine.Tilt

private theorem mean_gap_interpolate {X Y N : ℝ} (hw : 0 < w) (hn : 0 < N)
    (hx : 0 ≤ X) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h₁ : X ≤ A/w^6*(N^4)⁻¹) (h₂ : X ≤ B/w^6*Y^2) (hy : 0 ≤ Y) :
    X ≤ ((A+B)/N^2)/w^6*Y := by
  apply le_of_sq_le_sq _ (by positivity)
  have he : A*B ≤ (A+B)^2 := by nlinarith only [sq_nonneg A,sq_nonneg B,mul_nonneg hA hB]
  rw [sq]
  refine (mul_le_mul h₁ h₂ hx (hx.trans h₁)).trans ?_
  exact le_trans (le_of_eq (by field_simp; ring)) ((mul_le_mul_of_nonneg_right he
    (show 0 ≤ Y^2/(N^4*w^12) by positivity)).trans_eq (by field_simp; ring))

theorem mean_gap :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧ ∀ {w N : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      4 ≤ N → ∀ {a b : Coordinates.Kinetic}, ‖a‖ ≤ 1/32 → ‖b‖ ≤ 1/32 → ‖b-a‖ ≤ (N^4)⁻¹ →
        ∀ x y : UnitTorus, ‖legWaves (stripValue (w^2) b - stripValue (w^2) a) (x-y)‖ ≤
          (B/N^2)/w^6*edge γ w x y := by
  obtain ⟨B,hb,H⟩ := stripValue_step_bound
  obtain ⟨D,γ,hd,hg,G⟩ := stripValue_decay
  have ht₀ := tiltPrice_pos
  refine ⟨tiltPrice+B+(D+D),γ/2,by positivity,by positivity,?_⟩
  intro w N hw hu hπ hn a b ha hb' hh x y
  have hp : 0 < N := by linarith
  have h₀ : ‖b-a‖ ≤ 1/32 := by
    refine hh.trans ?_
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      ((by norm_num : (32:ℝ) ≤ 4^4).trans (pow_le_pow_left₀ (by norm_num) hn 4))
  have ht := sq_pos_of_pos hw
  have h₁ : ‖a‖ ≤ 1/8 := ha.trans (by norm_num)
  have h₂ : ‖b‖ ≤ 1/8 := hb'.trans (by norm_num)
  have he : legWaves (stripValue (w^2) b - stripValue (w^2) a) (x-y) =
      legWaves (stripValue (w^2) b) (x-y) - legWaves (stripValue (w^2) a) (x-y) := by
    have hc := legWaves_sum (stripValue_sum ht h₂) (x-y)
    have hd' := legWaves_sum (stripValue_sum ht h₁) (x-y)
    unfold legWaves unitKernelSeries
    rw [← hc.tsum_sub hd']
    apply tsum_congr
    intro k
    simp only [Pi.sub_apply,Complex.ofReal_sub,sub_mul]
  rw [he]
  refine mean_gap_interpolate hw hp (norm_nonneg _) (by positivity) (by positivity)
    ((H hw hu hπ ha hb' h₀ x y).trans (mul_le_mul_of_nonneg_left hh (by positivity))) ?_
    (Real.exp_pos _).le
  refine (norm_sub_le _ _).trans ((add_le_add (G hw hu hπ h₂ x y) (G hw hu hπ h₁ x y)).trans_eq ?_)
  unfold Shield.Alarm.OffBall.Source.edge
  rw [sq,← Real.exp_add,show -(γ/2)*(dist x y/w) + -(γ/2)*(dist x y/w) = -γ*(dist x y/w) by ring]
  ring

end Critical.LinearFlow.Meter
