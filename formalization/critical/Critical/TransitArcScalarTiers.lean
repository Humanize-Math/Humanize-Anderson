import Critical.TransitArcScalarImprove

noncomputable section
namespace Critical.Tangent.Cubic.Ordered
open PAM4D FixedMass MeasureTheory Modes Filter Topology Set
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {ι : Type} [Fintype ι]
variable {s r y A D : ℝ}
open Shield.Alarm.Mass (radiusTime pos)
open Warm (leg leg_pos)
open Feed (Rising Each relativeJumps)

variable {tick fee : ℕ → ℝ}  {i m : ℕ}
local notation "n" => Fintype.card ι

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {Y : ℕ → ℝ → Channels Ω} {H g T : ℝ}

def factor (H g r t : ℝ) (k : ℕ) := if 3 ≤ k then grow (H^2*g) 1 r t else 1

def tiers (μ : Measure Ω) (V : Channels Ω) (H g T r t : ℝ) :=
  Book μ V (radiusTime t) 5
    (fun k => H*g^k*factor H g r t k)
    (fun k => H*T*g^(k-1)*factor H g r t k)

variable {j : ℕ} {t : ℝ}

theorem sharpen (hh : 0 < H) (hg : 0 < g) (ht : 0 < T)
    (hc : crude μ (Y j t) (radiusTime t) H g T)
    (hi : ∀ {α : Type} [Fintype α] [DecidableEq α], 3 ≤ Fintype.card α →
      Fintype.card α ≤ 5 → ∀ p q : α → I, Improved μ Y p q H g T r j t) :
    tiers μ (Y j t) H g T r t := by
  have hp (k : ℕ) : 0 < factor H g r t k := by
    unfold factor
    split
    · exact grow_pos (by positivity) zero_le_one _ _
    exact zero_lt_one
  refine ⟨fun i => mul_nonneg (by positivity) (hp i).le,
    fun i => mul_nonneg (by positivity) (hp i).le,?_⟩
  intro α _ _ hn hu p q
  by_cases ha : 3 ≤ Fintype.card α
  · have hb := hi ha hu p q
    have hc₁ : H*g^Fintype.card α*factor H g r t (Fintype.card α) =
        grow (H^3*g^(Fintype.card α+1)) (H*g^Fintype.card α) r t := by
      rw [factor,if_pos ha,pow_succ]
      unfold grow
      ring
    have hc₂ : H*T*g^(Fintype.card α-1)*factor H g r t (Fintype.card α) =
        grow (H^3*(T*g^Fintype.card α)) (H*T*g^(Fintype.card α-1)) r t := by
      rw [factor,if_pos ha,show g^Fintype.card α = g^(Fintype.card α-1)*g by
        rw [← pow_succ,Nat.sub_add_cancel hn]]
      unfold grow
      ring
    rw [hc₁,hc₂]
    exact hb
  rw [factor,if_neg ha,mul_one,mul_one]
  exact hc.read hn (by omega) p q

theorem tiers.pairs (H g T r t : ℝ) :
    PairCap 4 (fun k => H*g^k*factor H g r t k)
      (fun k => H*T*g^(k-1)*factor H g r t k)
      (H^2*(g^5*grow (H^2*g) 1 r t))
      (H^2*(T*g^4*grow (H^2*g) 1 r t)) := by
  intro l m hl hm he
  have hf : factor H g r t l*factor H g r t m = grow (H^2*g) 1 r t := by
    by_cases h : 3 ≤ l
    · simp only [factor,if_pos h,if_neg (by omega : ¬3 ≤ m),mul_one]
    simp only [factor,if_neg h,if_pos (by omega : 3 ≤ m),one_mul]
  have h₁ : g^l*g^m = g^5 := by rw [← pow_add,he]
  have h₂ : g^(l-1)*g^m = g^4 := by rw [← pow_add,show l-1+m = 4 by omega]
  constructor
  · rw [← h₁,← hf]
    exact le_of_eq (by ring)
  rw [← h₂,← hf]
  exact le_of_eq (by ring)

end Critical.Tangent.Cubic.Ordered
