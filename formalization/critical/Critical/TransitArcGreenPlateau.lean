import Critical.TransitArcGreenTop
import Critical.TransitArcGreenLayout
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate ContinuousMap
local instance arcGreenBallFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 370000
open Profile Metric

theorem ball_plateau (y : UnitTorus) {r : ℝ} (hr : 0 < r) (hu : r ≤ 1) :
    ∃ P : UnitTorusOperator, ‖P‖ ≤ 1 ∧ Nonempty (Plateau P (radius y r) (Metric.ball y (16*r))) := by
  let f : C(UnitTorus,ℝ) :=
    ⟨fun x => max 0 (min 1 (16 - dist x y/r)), by fun_prop⟩
  let U := complexify f
  have hm : Plateau (torusMultiplication U) (radius y r) (Metric.ball y (16*r)) := {
    m := U
    acts := torusMultiplication_coe _
    norm := by
      intro x
      change ‖(f x:ℂ)‖ ≤ 1
      have hf : 0 ≤ f x := le_max_left _ _
      rw [Complex.norm_real,Real.norm_of_nonneg hf]
      exact max_le zero_le_one (min_le_left _ _)
    top := by
      intro x hx
      have hh := (div_le_iff₀ hr).mpr (far_bound y hr hu x hx)
      have he : f x = 1 := by
        change max (0:ℝ) (min 1 (16 - dist x y/r)) = 1
        rw [min_eq_left (by linarith only [hh]),max_eq_right zero_le_one]
      change (f x:ℂ) = 1
      rw [he,Complex.ofReal_one]
    zero := by
      intro x hx
      have hh := (le_div_iff₀ hr).mpr (not_lt.mp (mt mem_ball.mpr hx))
      have he : f x = 0 := max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hh))
      change (f x:ℂ) = 0
      rw [he,Complex.ofReal_zero] }
  exact ⟨_,(hm.restricts ball_subset_closedBall).norm,⟨hm⟩⟩

end Critical.Collar

namespace Critical.Shield.Method.Vary.Gauge.Board.Green
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass InnerProductSpace ComplexConjugate
open Critical.Collar
local instance arcBoostDistanceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {Ω : Type} [MeasurableSpace Ω] {β t : ℝ} (b : Contact (ℕ → Ω) β)

theorem boost_small (z : ℕ → Ω) (ht : 0 < t) (hu : t ≤ b.S) :
    Positive (Critical.Collar.boost (b.b.A z) t) := by
  constructor
  · intro u v
    simp only [Critical.Collar.boost,LinearMap.add_apply,LinearMap.smul_apply,Submodule.subtype_apply,
      inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,map_ofNat,b.b.symmetric z]
  · intro u
    have hc : ‖b.a.L b.s‖ ≤ b.S⁻¹ := by
      unfold RealAxis.HeatSymbol.L
      exact torusFourierMultiplier_norm_le _ _ _
    have hs := b.positive
    have hn : (⟪b.a.L b.s u,(u:UnitTorusL2)⟫_ℂ).re ≤ b.S⁻¹*‖(u:UnitTorusL2)‖^2 :=
      (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_of_opNorm_le _ hc _)
          (norm_nonneg _)).trans_eq (by ring)))
    have hh := mul_le_mul_of_nonneg_left hn hs.le
    rw [mul_inv_cancel_left₀ hs.ne'] at hh
    have he := (mul_nonneg b.pos.le (sq_nonneg _)).trans (b.gap z u)
    change 0 ≤ b.S*(⟪b.b.A z u+b.a.L b.s u,(u:UnitTorusL2)⟫_ℂ).re at he
    rw [inner_add_left,Complex.add_re] at he
    have h₀ : 0 ≤ b.S*(⟪b.b.A z u,(u:UnitTorusL2)⟫_ℂ).re + ‖(u:UnitTorusL2)‖^2 :=
      by linarith only [he,hh]
    rw [boost_diag,Critical.Collar.energy]
    apply le_of_mul_le_mul_left _ hs
    linarith only [mul_nonneg ht.le h₀,mul_le_mul_of_nonneg_right hu (sq_nonneg ‖(u:UnitTorusL2)‖),
      mul_nonneg hs.le (sq_nonneg ‖(u:UnitTorusL2)‖)]

end Critical.Shield.Method.Vary.Gauge.Board.Green
