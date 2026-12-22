import Critical.TransitArcScalarSurface
import Critical.TransitArcScalarArea
import Critical.TransitArcScalarDilate

noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovMixedTableFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance ovMixedTableProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {u : ℂ}
open scoped ENNReal

open Shield.Alarm.OffBall Shield.Method
variable {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {ι : Type} {x y : ι → UnitTorus} {R δ : ℝ} {ε : ℝ → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

open Cluster
variable [Fintype ι] [DecidableEq ι] {U : Tap → Slot (ℕ → Ω)}

open Ordered (width Book raw linear nodes tube)

def setupCost (n : ℕ) (C : ℝ) :=
  Real.exp 2 * Cluster.cost (Fin n) * C^(2*n-1)

theorem setupCost_nonneg (n : ℕ) (hC : 0 ≤ C) : 0 ≤ setupCost n C :=
  mul_nonneg (mul_nonneg (Real.exp_pos _).le (Cluster.cost_nonneg _)) (pow_nonneg hC _)

namespace Surface

theorem finite (h : Surface W U s r (g/s^3) (H/s^3))
    (hc : Warm.CellBudget s r C) {n : ℕ} (hn : 1 ≤ n) (hu : n ≤ 6)
    (p q : Fin n → I) :
    ‖Ordered.raw ν₀ (nodes (bands U) p q)‖ ≤ width s n * (setupCost n C*g^n) ∧
    ‖linear ν₀ (nodes (bands U) p q)‖ ≤
      width s n * (n * (setupCost n C*H*g^(n-1))) := by
  have hh : Fintype.card (Fin n) ≤ 6 := by simpa using hu
  have hs := hc.positive
  constructor
  · refine (h.plain_estimate hc hh ⟨0,hn⟩ p q).trans_eq ?_
    unfold areaCharge setupCost
    rw [Fintype.card_fin,Ordered.absorb_plain hs hn]
  refine (h.first_estimate hc hh ⟨0,hn⟩ p q).trans_eq ?_
  unfold areaCharge setupCost
  rw [Fintype.card_fin,Ordered.absorb_mark hs hn,mul_left_comm]

theorem book (h : Surface W U s r (g/s^3) (H/s^3))
    (hc : Warm.CellBudget s r C) (hg : 0 ≤ g) (hh : 0 ≤ H) {V : Channels (ℕ → Ω)}
    (he : bands U = slots s V) :
    Book ν₀ V s 6 (fun n => setupCost n C*g^n)
      (fun n => n * (setupCost n C*H*g^(n-1))) := by
  have hC := zero_le_one.trans hc.cost
  refine ⟨fun n => mul_nonneg (setupCost_nonneg n hC) (pow_nonneg hg _),
    fun n => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
      (mul_nonneg (setupCost_nonneg n hC) hh) (pow_nonneg hg _)),?_⟩
  intro α _ _ hn hu p q
  let e := (Fintype.equivFin α).symm
  have hx := h.finite hc hn hu (p ∘ e) (q ∘ e)
  rw [he] at hx
  have h₀ : nodes (slots s V) (p ∘ e) (q ∘ e) = (nodes (slots s V) p q) ∘ e := rfl
  rw [h₀,Ordered.raw_reindex,Ordered.linear_reindex,Ordered.raw_scale,Ordered.linear_scale] at hx
  exact hx

end Surface
end Warm
end Critical.Tangent.Cubic
