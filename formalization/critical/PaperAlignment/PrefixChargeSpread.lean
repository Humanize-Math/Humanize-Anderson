import PaperAlignment.PrefixChargeRaw
import Critical.PairPrefixLocal

/-! The covariance error has a strictly smaller order than g squared
after integration. The square root is chosen only for this estimate. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Scan
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance paperChargeSpreadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 860000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {c H D κ : ℝ} {n : ℕ}

open Force

variable {C A R g x γ η K : ℝ} {F G : Ends (Fin 2) → ℂ}

theorem difference_spread (hg : 0 < g) (hu : g ≤ 1) (hC : 0 ≤ C) (hA : 0 ≤ A) (hR : 0 ≤ R)
    (hγ : 0 < γ) (hη : 0 < η) (hF : Spread γ (Real.exp x) C F)
    (hG : Spread η (Real.exp x) (A*g^2) G)
    (hd : ∀ z, ‖F z-G z‖ ≤ R*g^3/(Real.exp x)^(6*2:ℕ)) :
    Spread (min γ η/769) (Real.exp x) ((R+C+A)*(g^2*Real.sqrt g)) (fun z => F z-G z) := by
  have h₁ := lower_rate hF hC le_rfl (min_le_left γ η)
  have h₂ := lower_rate hG (by positivity)
    (mul_le_of_le_one_right hA (pow_le_one₀ hg.le hu)) (min_le_right γ η)
  have h₃ : Spread (min γ η) (Real.exp x) (C+A) (fun z => F z-G z) := by
    intro z i j
    rw [add_div,add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h₁ z i j) (h₂ z i j))
  have hs := Real.sqrt_pos.mpr hg
  have he : (Real.sqrt g)^5 = g^2*Real.sqrt g := by
    rw [show (5:ℕ) = 2*2+1 from rfl,pow_succ,pow_mul,Real.sq_sqrt hg.le]
  have h₄ : (Real.sqrt g)⁻¹*(R*g^3) + Real.sqrt g^768*(C+A) ≤ (R+C+A)*(g^2*Real.sqrt g) := by
    have hu' := pow_le_pow_of_le_one hs.le (Real.sqrt_le_one.mpr hu) (by decide : (5:ℕ) ≤ 768)
    rw [he] at hu'
    rw [add_assoc R C A,add_mul,mul_comm _ (C+A)]
    refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_left hu' (by positivity))
    rw [inv_mul_eq_div,div_eq_iff hs.ne',mul_assoc R,mul_assoc (g^2),
      ← sq,Real.sq_sqrt hg.le,pow_succ g 2]
  exact lower_rate (h₃.refine_bound hs hd) (by positivity) h₄ le_rfl

end Critical.Shield.Alarm.OffBall.Source.Boot
