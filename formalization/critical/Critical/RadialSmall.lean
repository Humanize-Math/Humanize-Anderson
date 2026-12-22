import Critical.RadialControl

/-! Interpolate with the square root of the coupling. The constant
in the cubic perturbation is absorbed on the tail, so the resulting
quadratic budget does not depend on the chosen mass corridor. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Scan
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance radialSmallFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 860000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {c H D κ : ℝ} {n : ℕ}

open Force

variable {C A R g x γ η K : ℝ} {F G : Ends (Fin 2) → ℂ}

theorem uniform_spread (hg : 0 < g) (hu : g ≤ 1) (hC : 0 ≤ C) (hA : 0 ≤ A) (hR : 0 ≤ R)
    (he : R * Real.sqrt g ≤ 1) (hγ : 0 < γ) (hη : 0 < η) (hF : Spread γ (Real.exp x) C F)
    (hG : Spread η (Real.exp x) (A*g^2) G)
    (hd : ∀ z, ‖F z-G z‖ ≤ R*g^3/(Real.exp x)^(6*2:ℕ)) :
    Spread (min γ η/769) (Real.exp x) ((1+C+A+A)*g^2) F := by
  have hp := lt_min hγ hη
  have h₁ := lower_rate hF hC le_rfl (min_le_left γ η)
  have h₂ := lower_rate hG (by positivity)
    (mul_le_of_le_one_right hA (pow_le_one₀ hg.le hu)) (min_le_right γ η)
  have h₃ : Spread (min γ η) (Real.exp x) (C+A) (fun z => F z-G z) := by
    intro z i j
    rw [add_div,add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h₁ z i j) (h₂ z i j))
  have hs := Real.sqrt_pos.mpr hg
  have ht := Real.sq_sqrt hg.le
  have h₄ : (Real.sqrt g)⁻¹*(R*g^3) + Real.sqrt g^768*(C+A) ≤ (1+C+A)*g^2 := by
    have hu₁ : (Real.sqrt g)⁻¹*(R*g^3) = (R*Real.sqrt g)*g^2 := by
      rw [inv_mul_eq_div,div_eq_iff hs.ne']
      linear_combination -R*g^2 * ht
    have hu₂ : Real.sqrt g^768 ≤ g^2 := by
      rw [show 768 = (2:ℕ)*384 by decide,pow_mul,ht]
      exact pow_le_pow_of_le_one hg.le hu (by decide)
    rw [hu₁,add_assoc (1:ℝ) C A,add_mul (1:ℝ),mul_comm _ (C+A)]
    exact add_le_add (mul_le_mul_of_nonneg_right he (sq_nonneg _))
      (mul_le_mul_of_nonneg_left hu₂ (by positivity))
  have h₅ := lower_rate (h₃.refine_bound hs hd) (by positivity) h₄ le_rfl
  have h₆ := lower_rate hG (by positivity) le_rfl
    (show min γ η/769 ≤ η by linarith only [hp,min_le_right γ η])
  intro z i j
  rw [add_mul _ A,add_div,add_mul]
  have hi := norm_add_le (F z-G z) (G z)
  rw [sub_add_cancel] at hi
  exact hi.trans (add_le_add (h₅ z i j) (h₆ z i j))


theorem coupling_margin (R : ℝ) (hr : 0 ≤ R) :
    ∀ᶠ N in atTop, ∀ i, Record.Corridor N i → R*Real.sqrt (coupling i.strength i.ε) ≤ 1 := by
  have he := ((tiny_zero.pow 256).const_mul (2*Real.pi)).sqrt.const_mul R
  simp only [zero_pow (by decide : (256:ℕ) ≠ 0),mul_zero,Real.sqrt_zero] at he
  filter_upwards [he.eventually (ge_mem_nhds zero_lt_one)] with N hn
  intro i hi
  exact le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (corridor_tiny hi)) hr) hn

end Critical.Shield.Alarm.OffBall.Source.Boot
