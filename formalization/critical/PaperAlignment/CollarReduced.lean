import PaperAlignment.CollarScalar

/-! Bilinear comparison at a common good anchor for general W. The geometric
data are exactly localization and the two unshifted commutator agreements.
No inverse, estimate for a perturbed source, or norm bound on Q is assumed. -/
noncomputable section
namespace Critical.Collar.General
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology LocalAverage
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 2300000

variable {Ω : Type*} [MeasurableSpace Ω] (b c : Sample Ω) (ω : Ω)
  {P E : UnitTorusOperator} {σ a t C K g x : ℝ}
  {M H : Hamiltonian} {χ : Cut}

theorem collar_scalar (hs : 0 < σ)
    (ht : 0 < t) (hg : 0 < g) (hc : 0 ≤ C) (hk : 0 ≤ K) (hp : ‖P‖ ≤ 1) (hm : t*σ ≤ 3)
    (ha : 0 ≤ a) (hu : t*a ≤ 1)
    (hM : ∀ u, M (unitTorusDomainConjugation u) = unitTorusL2Conjugation (M u))
    (hE : ∀ u, E (unitTorusL2Conjugation u) = unitTorusL2Conjugation (E u))
    (r : Zone M P t C)
    (d : Zone (pencil b ω P (g/t) 0 x) P t C)
    (d' : Zone (pencil c ω P (g/t) 0 x) P t C)
    (h : Frame d r H χ a K E) (h' : Frame d' r H χ a K E)
    {f k : UnitTorusL2} (hreal : unitTorusL2Conjugation k = k)
    (u v : UnitTorusDomain) (hf : add M (scalar σ) u = f) (hv : add M (scalar σ) v = k) :
    ‖⟪k,(general c ω P (g/t) (scalar σ) x - general b ω P (g/t) (scalar σ) x) f⟫_ℂ‖ ≤
      (1920*(C+2)^2 * Frame.cost C K ^ 2) * t⁻¹ *
        reduced E t u f * reduced E t v k *
        (8 + ‖generalTest c ω P g t (scalar σ) x‖ + ‖generalTest b ω P g t (scalar σ) x‖) := by
  obtain ⟨hW,hw,hn,hl⟩ := scalar_facts hs
  have he := collar b c ω hs hW hw ht hg hc hk hp (by rwa [hn])
    ha hu hM hE r d d' h h' hreal u v hf hv
  rw [hl,show (2:ℝ)^3 = 8 by norm_num] at he
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have h₁ := scalar_amplitude ht hs hm E u f
  have h₂ := scalar_amplitude ht hs hm E v k
  have hf₀ : 0 ≤ reduced E t u f := Real.sqrt_nonneg _
  have hk₀ : 0 ≤ amplitude E (scalar σ) t v k := Real.sqrt_nonneg _
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂ hk₀ (by positivity)).trans_eq ?_
  ring

end Critical.Collar.General
