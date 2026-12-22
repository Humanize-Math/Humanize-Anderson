import Critical.PairPrefixInitial

/-! A decaying majorant for the difference between the true and
linear kernels.  The interpolation parameter can be the coupling
itself because the pointwise error is cubic. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Scan
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance pairPrefixLocalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 860000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {c H D κ : ℝ} {n : ℕ}

open Force

variable {C A R g x γ η K : ℝ} {F G : Ends (Fin 2) → ℂ}

theorem lower_rate (h : Spread γ (Real.exp x) C F) (hC : 0 ≤ C)
    (hK : C ≤ K) (hη : η ≤ γ) : Spread η (Real.exp x) K F := by
  intro z i j
  have hk := hC.trans hK
  exact (h z i j).trans (mul_le_mul
    (div_le_div_of_nonneg_right hK (by positivity))
    (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hη
      (div_nonneg dist_nonneg (Real.exp_pos _).le)))) (Real.exp_pos _).le (by positivity))

theorem error_spread (hg : 0 < g) (hu : g ≤ 1) (hC : 0 ≤ C) (hA : 0 ≤ A) (hR : 0 ≤ R)
    (hγ : 0 < γ) (hη : 0 < η) (hF : Spread γ (Real.exp x) C F)
    (hG : Spread η (Real.exp x) (A*g^2) G)
    (hd : ∀ z, ‖F z-G z‖ ≤ R*g^3/(Real.exp x)^(6*2:ℕ)) :
    Spread (min γ η/769) (Real.exp x) ((R+C+A+A)*g^2) F := by
  have hp := lt_min hγ hη
  have h₁ := lower_rate hF hC le_rfl (min_le_left γ η)
  have h₂ := lower_rate hG (by positivity)
    (mul_le_of_le_one_right hA (pow_le_one₀ hg.le hu)) (min_le_right γ η)
  have h₃ : Spread (min γ η) (Real.exp x) (C+A) (fun z => F z-G z) := by
    intro z i j
    rw [add_div,add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h₁ z i j) (h₂ z i j))
  have h₄ : g⁻¹*(R*g^3) + g^768*(C+A) ≤ (R+C+A)*g^2 := by
    rw [show g⁻¹*(R*g^3) = R*g^2 by field_simp; ring,add_assoc R C A,add_mul R,mul_comm _ (C+A)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hg.le hu (by decide)) (by positivity))
  have h₅ := lower_rate (h₃.refine_bound hg hd) (by positivity) h₄ le_rfl
  have h₆ := lower_rate hG (by positivity) le_rfl
    (show min γ η/769 ≤ η by linarith only [hp,min_le_right γ η])
  intro z i j
  rw [add_mul _ A,add_div,add_mul]
  have hi := norm_add_le (F z-G z) (G z)
  rw [sub_add_cancel] at hi
  exact hi.trans (add_le_add (h₅ z i j) (h₆ z i j))

def ratioBound (L B : ℝ) := Real.sqrt (8*(L+B+1)*Real.exp 2)

theorem start_ratio (h : v.p.Born W φ L B c) :
    v.p.i.ε ≤ ratioBound L B * Real.exp (start v) := by
  let i := v.p.i
  have hu := h.origin.start
  have hl := hu.hl
  have hb := hu.hb
  have hd : 0 < 8*(L+B+1) := by positivity
  have he : i.ε^2 = Real.exp (-(2*i.length)) := by
    rw [Real.exp_neg,← Seed.inv_sq,one_div,inv_inv]
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
  rw [mul_pow,Real.sq_sqrt (by positivity),start_sq,h.time,micro,
    he,mul_comm _ (Real.exp 2),mul_assoc,mul_div_cancel₀ _ hd.ne',← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [Nat.floor_le i.length_pos.le])

end Critical.Shield.Alarm.OffBall.Source.Boot
