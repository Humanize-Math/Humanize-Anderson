import Critical.ContactQuarterPolar

/-! Local forms tested on the reduced heat vectors. The inverse
has size w² and the two source vectors each have size w⁻⁴. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open Trajectory.FirstContact.Contact
open scoped FixedMass Topology InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable {a : RealAxis.HeatSymbol} {d : Kinetic} {w δ R κ C γ ε : ℝ} {x y : UnitTorus}
  {F : UnitTorus → UnitTorusL2}

theorem close_response (hw : 0 < w) (hu : w ≤ 1) (hd : 0 < δ)
    (hk : 0 < κ) (hg : 0 < γ) (he : 0 ≤ ε)
    (p q : Medium a d (w^2) δ) (hp : p.Localize κ) (hq : q.Localize κ)
    (hh : FormError (ham p) (ham q) (w^2) ε (testing (48*(R*w)) x))
    (hf : LocalRows F w C γ) (hy : dist x y ≤ R*w) :
    w^6*‖⟪F x,p.step.R (F y)⟫_ℂ - ⟪F x,q.step.R (F y)⟫_ℂ‖ ≤
      4*readingCost δ C κ * Real.exp (-(min κ γ*R)) + 16*C^2/δ^2*ε := by
  have hr : 0 ≤ R := nonneg_of_mul_nonneg_left (dist_nonneg.trans hy) hw
  have hx : dist x x ≤ R*w := (dist_self _).trans_le (mul_nonneg hr hw.le)
  have h₁ := Close.shell_bound hw hu hk hr hx (hf.bound x) (hf.close x R)
  have h₂ := Close.shell_bound hw hu hk hr hy (hf.bound y) (hf.close y R)
  have hs := complex_response hw hd he p q hp hq hh h₁ h₂ (hf.bound x) (hf.bound y)
  let E := Real.exp (-(min κ γ*R))
  have hl : E ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr
    (mul_nonneg (le_min hk.le hg.le) hr))
  rw [← p.R_symm,← q.R_symm]
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans
    (le_trans (b := 4*readingCost δ C κ*E^2 + 16*C^2/δ^2*ε) (le_of_eq ?_) ?_)
  · unfold readingCost E
    field_simp
    ring
  · exact add_le_add_right (mul_le_mul_of_nonneg_left
      (pow_le_of_le_one (Real.exp_pos _).le hl (by decide : (2:ℕ) ≠ 0))
      (show 0 ≤ 4*readingCost δ C κ by unfold readingCost; positivity)) _

end Critical.Shield.Alarm.OffBall.Collar
