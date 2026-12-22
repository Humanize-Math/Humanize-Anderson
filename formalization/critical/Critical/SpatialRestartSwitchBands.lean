import Critical.SpatialRestartSwitchPair
import Critical.TransitArcScalarTable



noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance switchHeaderBandsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
set_option synthInstance.maxSize 1024
open ProbabilityTheory
open scoped NNReal
local notation "χ" => compactTorusCharacter 1

local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
variable {s : ℝ} {Q : Measure UnitTorus}
local instance switchHeaderBandsProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

open Shield.Alarm.OffBall Shield.Method
variable {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {ι : Type} {x y : ι → UnitTorus} {R δ : ℝ} {ε : ℝ → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Ordered (width linear nodes tube legs_prod tube_pos)

variable [Fintype ι]
theorem raw_diff (μ : Measure Ω) (s : ℝ) (V Y : Channels Ω) (p q : ι → I) :
    ‖Ordered.raw μ (nodes (slots s V) p q) - Ordered.raw μ (nodes (slots s Y) p q)‖ =
      tube s p q * ‖Ordered.raw μ (nodes V p q) - Ordered.raw μ (nodes Y p q)‖ := by
  have he (V : Channels Ω) : Ordered.raw μ (nodes (slots s V) p q) =
      (tube s p q : ℂ) * Ordered.raw μ (nodes V p q) := by
    rw [← legs_prod]
    exact uvOrderedCumulant_mul_slots
      (fun i => (leg s (p i):ℂ)*leg s (q i)) (fun i => (V (p i) (q i)).value)
  rw [he,he,←mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (tube_pos _ _ _).le]

variable [DecidableEq ι]
theorem marked_diff (μ : Measure Ω) (s : ℝ) (V Y : Channels Ω) (p q : ι → I) :
    ‖linear μ (nodes (slots s V) p q) - linear μ (nodes (slots s Y) p q)‖ =
      tube s p q * ‖linear μ (nodes V p q) - linear μ (nodes Y p q)‖ := by
  have he (V : Channels Ω) : linear μ (nodes (slots s V) p q) =
      (tube s p q : ℂ) * linear μ (nodes V p q) := by
    rw [← legs_prod,linear,linear,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold Ordered.markedAt
    rw [← uvOrderedCumulant_mul_slots]
    apply congrArg (uvOrderedCumulant μ)
    funext j
    by_cases hj : j = i
    · simp only [if_pos hj]; rfl
    simp only [if_neg hj]
    rfl
  rw [he,he,←mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (tube_pos _ _ _).le]

namespace MatchedPair
variable {U V : Tap → Slot (ℕ → Ω)} {σ N : ℝ}
    (h : MatchedPair (Seed.product P : Measure (ℕ → Ω)) U V s t σ) (hu : Surface W U s r (g/s^3) (H/s^3))
    (hv : Surface W V s r (g/s^3) (H/s^3)) (hc : CellBudget s r C) (ht : 8 ≤ t)
    (ha : s ≤ Real.exp (-t)) (hg : g ≤ 1) (hN : 1 ≤ N) (hσ : 0 ≤ σ) (hH : H ≤ N*σ)
include h hu hv hc ht ha hg hN hσ hH

theorem finite_turn (hn : 1 ≤ n) (hl : n ≤ 5) (p q : Fin n → I) :
    let a := switchCost (Fin n) * Real.exp (-t/16) * C^(2*n-1)
    ‖Ordered.raw ν₀ (nodes (bands U) p q) - Ordered.raw ν₀ (nodes (bands V) p q)‖ ≤ width s n * a ∧
    ‖linear ν₀ (nodes (bands U) p q) - linear ν₀ (nodes (bands V) p q)‖ ≤
      width s n * (a * n * N * σ) := by
  intro a
  have hh : Fintype.card (Fin n) ≤ 5 := by simpa using hl
  have he := Ordered.absorb_plain hc.positive hn C 1
    (switchCost (Fin n) * Real.exp (-t/16))
  rw [one_pow,mul_one] at he
  constructor
  · refine (h.raw_bound hu hv hc ht ha hg hh ⟨0,hn⟩ p q).trans_eq ?_
    rw [Fintype.card_fin]
    unfold a
    rw [←he]
    ring
  refine (h.linear_bound hu hv hc ht ha hg hh ⟨0,hn⟩ p q hN hσ hH).trans_eq ?_
  rw [Fintype.card_fin]
  unfold a
  have he' := congrArg (fun x : ℝ => x * (n:ℝ) * N * σ) he
  dsimp only at he'
  rw [show width s n * (switchCost (Fin n)*Real.exp (-t/16)*C^(2*n-1)*n*N*σ) =
      width s n * (switchCost (Fin n)*Real.exp (-t/16)*C^(2*n-1))*n*N*σ by ring, ←he']
  ring

theorem turn {L : ℝ} {Y Z : Channels (ℕ → Ω)}
    (hy : bands U = slots s Y) (hz : bands V = slots s Z)
    (hn : 1 ≤ Fintype.card ι) (hl : Fintype.card ι ≤ 5)
    (hf : switchCost (Fin (Fintype.card ι)) * Real.exp (-t/16) *
      C^(2*Fintype.card ι-1) * (Fintype.card ι:ℝ) * N ≤ L) (p q : ι → I) :
    tube s p q * ‖Ordered.raw ν₀ (nodes Y p q) - Ordered.raw ν₀ (nodes Z p q)‖ ≤ width s (Fintype.card ι)*L ∧
    tube s p q * ‖linear ν₀ (nodes Y p q) - linear ν₀ (nodes Z p q)‖ ≤
      width s (Fintype.card ι)*(L*σ) := by
  let e := (Fintype.equivFin ι).symm
  have hh := h.finite_turn hu hv hc ht ha hg hN hσ hH hn hl (p ∘ e) (q ∘ e)
  dsimp only at hh
  have h₀ (Y : Channels (ℕ → Ω)) :
      nodes (slots s Y) (p ∘ e) (q ∘ e) = (nodes (slots s Y) p q) ∘ e := rfl
  rw [hy,hz,h₀,h₀,Ordered.raw_reindex,Ordered.raw_reindex,
    Ordered.linear_reindex,Ordered.linear_reindex,raw_diff,marked_diff] at hh
  have hw := (Ordered.width_pos hc.positive (Fintype.card ι)).le
  have hm := switchCost_nonneg (Fin (Fintype.card ι))
  have hc' := zero_le_one.trans hc.cost
  have hj : 1 ≤ (Fintype.card ι:ℝ) := by exact_mod_cast hn
  refine ⟨hh.1.trans (mul_le_mul_of_nonneg_left ?_ hw),
    hh.2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf hσ) hw)⟩
  exact le_trans (le_mul_of_one_le_right (by positivity) hj)
    ((le_mul_of_one_le_right (by positivity) hN).trans hf)

end MatchedPair

end Warm
end Critical.Tangent.Cubic

