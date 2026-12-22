import PaperAlignment.UnitPair

noncomputable section
namespace Critical.Collar.Units
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology LocalAverage General
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {Ω : Type*} [MeasurableSpace Ω] {b c : Sample Ω} {ω : Ω}
  {P E W : UnitTorusOperator} {σ a t C K g x r v : ℝ}
  {M H : Hamiltonian} {χ : Cut}

theorem scalar_paired (b c : Sample Ω) (ω : Ω) (hr : 0 < r) (htr : t ≤ r)
    (hs : 0 < σ)
    (ht : 0 < t) (hg : 0 < g) (hc : 0 ≤ C) (hk : 0 ≤ K) (hp : ‖P‖ ≤ 1) (hm : σ ≤ 1)
    (ha : 0 ≤ a) (hu : t*a ≤ 1)
    (hM : ∀ u, M (unitTorusDomainConjugation u) = unitTorusL2Conjugation (M u))
    (hE : ∀ u, E (unitTorusL2Conjugation u) = unitTorusL2Conjugation (E u))
    (s : Zone M P t C)
    (d : Zone (pencil b ω P (g/t) 0 x) P t C)
    (d' : Zone (pencil c ω P (g/t) 0 x) P t C)
    (h : Frame d s H χ a K E) (h' : Frame d' s H χ a K E)
    {f k : UnitTorusL2} (hreal : unitTorusL2Conjugation k = k)
    (u z : UnitTorusDomain) (hf : add ((r:ℂ) • M) (scalar σ) u = f) (hz : add ((r:ℂ) • M) (scalar σ) z = k) :
    ‖⟪k,(scaled c ω P g t r (scalar σ) x - scaled b ω P g t r (scalar σ) x) f⟫_ℂ‖ ≤
      (1920*(C+2)^2 * Frame.cost C K ^ 2) * (t/r)⁻¹ *
        reduced E (t/r) u f * reduced E (t/r) z k *
        (8 + ‖localQ c ω P g t r (scalar σ) x‖ + ‖localQ b ω P g t r (scalar σ) x‖) := by
  obtain ⟨hW,hw,hn,hl⟩ := scalar_facts hs
  have hm' : t/r*σ ≤ 3 := (mul_le_of_le_one_left hs.le
    ((div_le_one hr).mpr htr)).trans (by linarith only [hm])
  have he := paired b c ω hr htr hs hW hw ht hg hc hk hp
    (by rw [hn]; linarith only [hm]) ha hu hM hE s d d' h h' hreal u z hf hz
  rw [hl,show (2:ℝ)^3 = 8 by norm_num] at he
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have h₁ := scalar_amplitude (div_pos ht hr) hs hm' E u f
  have h₂ := scalar_amplitude (div_pos ht hr) hs hm' E z k
  have hf₀ : 0 ≤ reduced E (t/r) u f := Real.sqrt_nonneg _
  have hk₀ : 0 ≤ amplitude E (scalar σ) (t/r) z k := Real.sqrt_nonneg _
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by positivity)) h₂ hk₀ (by positivity)).trans_eq ?_
  ring

#print axioms averaged
#print axioms paired
#print axioms scalar_paired
end Critical.Collar.Units
