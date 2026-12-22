import PaperAlignment.CollarTail

/-! Bilinear comparison at a common good anchor for general W. The geometric
data are exactly localization and the two unshifted commutator agreements.
No inverse, estimate for a perturbed source, or norm bound on Q is assumed. -/
noncomputable section
namespace Critical.Collar.General
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology LocalAverage
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 2300000

theorem prices {C H q r : ℝ} (hc : 0 ≤ C) (hh : 1 ≤ H) (hq : 0 ≤ q) (hr : 0 ≤ r) :
    price C H (price C H q) + price C H (price C H r) ≤
      120*(C+2)^2*(H^3+q+r) := by
  have he : H ≤ H^3 := by simpa using pow_le_pow_right₀ hh (show 1 ≤ 3 by decide)
  have he' : (120 + 90*C) ≤ 120*(C+2)^2 := by nlinarith
  have he'' : 9*(C+1)^2 ≤ 120*(C+2)^2 := by nlinarith
  have h₁ := mul_le_mul he' he (zero_le_one.trans hh) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_right he'' (add_nonneg hq hr)
  unfold price
  linarith only [h₁,h₂]

variable {Ω : Type*} [MeasurableSpace Ω] (b c : Sample Ω) (ω : Ω)
  {P E W : UnitTorusOperator} {σ a t C K g x : ℝ}
  {M H : Hamiltonian} {χ : Cut}

theorem collar (hs : 0 < σ) (hW : Dissipative W σ) (hw : RealShift W)
    (ht : 0 < t) (hg : 0 < g) (hc : 0 ≤ C) (hk : 0 ≤ K) (hp : ‖P‖ ≤ 1) (hm : t*‖W‖ ≤ 3)
    (ha : 0 ≤ a) (hu : t*a ≤ 1)
    (hM : ∀ u, M (unitTorusDomainConjugation u) = unitTorusL2Conjugation (M u))
    (hE : ∀ u, E (unitTorusL2Conjugation u) = unitTorusL2Conjugation (E u))
    (r : Zone M P t C)
    (d : Zone (pencil b ω P (g/t) 0 x) P t C)
    (d' : Zone (pencil c ω P (g/t) 0 x) P t C)
    (h : Frame d r H χ a K E) (h' : Frame d' r H χ a K E)
    {f k : UnitTorusL2} (hreal : unitTorusL2Conjugation k = k)
    (u v : UnitTorusDomain) (hf : add M W u = f) (hv : add M W v = k) :
    ‖⟪k,(general c ω P (g/t) W x - general b ω P (g/t) W x) f⟫_ℂ‖ ≤
      (120*(C+2)^2 * Frame.cost C K ^ 2) * t⁻¹ *
        amplitude E W t u f * amplitude E W t v k *
        (loss W σ ^ 3 + ‖generalTest c ω P g t W x‖ + ‖generalTest b ω P g t W x‖) := by
  let s := side b ω P x (div_pos hg ht) hs hW ht hc hp hm d
  let s' := side c ω P x (div_pos hg ht) hs hW ht hc hp hm d'
  let v' := unitTorusDomainConjugation v
  have hv' : add M W.adjoint v' = k := real_solution hM hw hreal v hv
  have hk₁ := h.residual ht hc hp ha hu hk v' hv'
  have hk₂ := h'.residual ht hc hp ha hu hk v' hv'
  have he : amplitude E W.adjoint t v' k = amplitude E W t v k := real_amplitude hE hw v
  rw [ContinuousLinearMap.adjoint.norm_map,he] at hk₁ hk₂
  have hsame (z : UnitTorusDomain) (V : UnitTorusOperator) :
      damped b ω P (g/t) V x (χ z) = damped c ω P (g/t) V x (χ z) := by
    change pencil b ω P (g/t) 0 x (χ z) + V (χ z) =
      pencil c ω P (g/t) 0 x (χ z) + V (χ z)
    rw [h.agree.local_eq,h'.agree.local_eq]
  have hcost : 0 ≤ Frame.cost C K := by unfold Frame.cost; positivity
  have hf₀ : 0 ≤ amplitude E W t u f := Real.sqrt_nonneg _
  have hk₀ : 0 ≤ amplitude E W t v k := Real.sqrt_nonneg _
  have he' := s.pair s' (mul_nonneg hcost hf₀) (mul_nonneg hcost hk₀)
    (χ u) (χ v') (hsame u W) (hsame v' W.adjoint)
    (h.residual ht hc hp ha hu hk u hf) hk₁
    (h'.residual ht hc hp ha hu hk u hf) hk₂
  have hfinal := he'.trans (mul_le_mul_of_nonneg_left
    (prices hc (one_le_loss W hs) (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (mul_nonneg hcost hk₀) (mul_nonneg hcost hf₀)))
  apply le_of_mul_le_mul_left _ ht
  refine hfinal.trans_eq ?_
  unfold localNorm generalTest
  field_simp
  ring

end Critical.Collar.General
