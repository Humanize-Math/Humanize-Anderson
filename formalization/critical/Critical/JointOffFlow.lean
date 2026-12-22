import Critical.JointOffNear

/-! Uniformity of the localization rates under the nonlinear
contraction, with separate rates for the medium and the connector. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 600000

variable {b c γ w A D H : ℝ} {M : Test} {x y : UnitTorus}
  {j : ℕ} {F : Tape j → Test}

theorem Local.slower (h : Local F w H b) (hw : 0 < w) (hh : 0 ≤ H) (hc : c ≤ b) :
    Local F w H c := by
  constructor
  · intro s u v
    exact (h.decay s u v).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right hc (div_nonneg dist_nonneg hw.le)))) (by positivity))
  · intro R hR z s t he x y hx hy
    have hr : 0 ≤ R := (by positivity : 0 ≤ w*(32*Real.pi)).trans
      ((le_div_iff₀ (by positivity : 0 < 32*Real.pi)).mp hR)
    exact (h.near R hR z s t he x y hx hy).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hc (by positivity))))
      (by positivity))

theorem Link.slower (h : Link M w D b) (hw : 0 < w) (hd : 0 ≤ D) (hc : c ≤ b) :
    Link M w D c := by
  intro u v
  exact (h u v).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hc) (div_nonneg dist_nonneg hw.le))) (by positivity))

theorem local_flow (hc : 0 < c) (hb : 0 < b) (hd : 0 ≤ D) (hh : 0 ≤ H) :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧ ∀ {w : ℝ}, 0 < w →
    ∀ {M : Test}, Link M w D c → ∀ {j : ℕ} {F : Tape j → Test},
      Local F w H b → Local (triple M ∘ F) w B γ := by
  let d := min c b
  have hp : 0 < d := lt_min hc hb
  obtain ⟨A,hA,h⟩ := edges (half_pos hp)
  let B := max (H^2*D*A^2) (4*(2*H*Real.exp d)^2*D*A^2)
  have he : d/(256*Real.pi) ≤ d/2 := div_le_div_of_nonneg_left hp.le zero_lt_two
    (by linarith only [Real.two_le_pi])
  refine ⟨B,d/(256*Real.pi),by unfold B; positivity,by positivity,?_⟩
  intro w hw M hm j F hf
  have hm' := hm.slower hw hd (min_le_left c b)
  have hf' := hf.slower hw hh (min_le_right c b)
  constructor
  · intro s x y
    have ha := triple_decay hp hw hd hh h hm' (hf'.edges s) x y
    rw [edge,neg_mul] at ha
    exact ha.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right he
        (div_nonneg dist_nonneg hw.le)))) (by positivity) (by unfold B; positivity))
  · intro R hR z s t he x y hx _
    have hr : 0 ≤ R := (by positivity : 0 ≤ w*(32*Real.pi)).trans
      ((le_div_iff₀ (by positivity : 0 < 32*Real.pi)).mp hR)
    exact (triple_near hp hw hd hh h hm' hf' hr hx he y).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (by positivity)) (by positivity))

end Critical.Shield.Alarm.OffBall.Source
