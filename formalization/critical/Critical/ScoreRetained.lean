import Critical.ScoreSquare

/-! The retained inequality on compact test functions, with a
deterministic error proportional to the earlier time ratio. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection
open FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped ENNReal FixedMass ComplexConjugate InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
set_option maxHeartbeats 420000

namespace Step
variable {b : Window} {δ α : ℝ} (y : Step b δ)

def error (δ α : ℝ) (k : RareWeakPDETest) :=
  8*δ + (4+α)*TestingScale.energy k * (2+‖k.asLp‖)

theorem retained (hd : 0 < δ) (r : Ray b (4/3*δ)) (ha : 0 ≤ α)
    (k : RareWeakPDETest) (q : UnitTorusDomain) (hq : (q:UnitTorusL2) = b.view.adjoint k.asLp)
    (he : b.t * ‖bareDomainOperator 1 q‖ ≤ TestingScale.energy k) :
    δ*(1-y.mark ha k.asLp)^2 + 2*⟪k.asLp,r.image⟫_ℝ ≤
      y.ratio*(error δ α k + y.bill r) + ‖k.asLp‖^2 + y.cost ha k.asLp := by
  obtain ⟨v,hv,hD⟩ := approximate b.a y.d y.kinetic y.p.step.pos ha q
  rw [hq] at hv hD
  let c := y.ratio * (4+α) * TestingScale.energy k
  let T := (y.s:ℂ) • diagonal b.a y.d y.s v
  let f := b.view.adjoint k.asLp
  have hh : ‖T-f‖ ≤ c := by
    refine hD.trans ?_
    have hr : 0 < y.ratio := div_pos y.p.step.pos b.pos
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he
      (show 0 ≤ y.ratio*(4+α) by positivity))
    have ht := b.pos
    unfold ratio
    exact le_of_eq (by field_simp; ring)
  have hi := (Complex.re_le_norm ⟪f-T,(r.low.u:UnitTorusL2)⟫_ℂ).trans (norm_inner_le_norm _ _)
  rw [inner_sub_left,Complex.sub_re,r.low.unit,mul_one,norm_sub_rev] at hi
  have hp := hi.trans hh
  have hn := b.lift_norm k.asLp
  have h₀ : ‖(v:UnitTorusL2)‖ ≤ ‖k.asLp‖ := by
    rw [hv]
    let S := terminalSmoothing α y.s ha y.p.step.pos
    exact ((S.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
      (show ‖S‖ ≤ 1 from torusFourierMultiplier_norm_le _ _ _))).trans hn
  have hc : ‖T‖ ≤ c + ‖k.asLp‖ := by
    linarith only [norm_sub_norm_le T f,hh,hn]
  have hy := ((Complex.re_le_norm ⟪T,(v:UnitTorusL2)⟫_ℂ).trans (norm_inner_le_norm _ _)).trans
    (mul_le_mul hc h₀ (norm_nonneg _) ((norm_nonneg _).trans hc))
  have hz : (v:UnitTorusL2) = y.heat ha k.asLp := hv
  rw [mark,cost,←hz,error,Ray.image,←b.lift_pair]
  have h := y.square hd r v
  dsimp only at h
  unfold c at *
  unfold T f at *
  linarith only [h,hp,hy]

end Step
end Critical.Shield.Alarm.Selection

