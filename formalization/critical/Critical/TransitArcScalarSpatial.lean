import Critical.TransitArcScalarSpan
import Critical.TransitArcScalarLocalize


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovMixedQuoteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance ovMixedQuoteProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

open Shield.Alarm.OffBall Shield.Method
variable {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {ι : Type} {x y : ι → UnitTorus} {R δ : ℝ} {ε : ℝ → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace LongEntry
open Cluster
variable [Fintype ι] {X : ι → (ℕ → Ω) → ℂ} {k : ι → ℕ}

theorem price (p : ι → Ends) (i : ι) (hn : Fintype.card ι ≤ 6)
    (hs : 0 < s) (hu : s ≤ 1) (hr : 1 ≤ r)
    (hk : Ordered.Mixed.Admissible k)
    (hw : ∀ j, Cable W (X j) (k j) (p j) (r*Real.sqrt s/400) (longShare s r)) :
    ‖uvOrderedCumulant ν₀ X‖ ≤ (Real.exp 2 * Cluster.cost ι) *
      cellProfile s r (length p i) (2*Fintype.card ι-1) := by
  have hr' := zero_lt_one.trans_le hr
  have hp := Cluster.cost_nonneg ι
  have hh : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
  by_cases hd : 2*r*Real.sqrt s ≤ length p i
  · have hd' := lt_of_lt_of_le (by positivity : 0 < 2*r*Real.sqrt s) hd
    obtain ⟨j,v,hj⟩ := far p i hn hd'
    have h := Cable.distant (x:=fun j => (p j).1) (y:=fun j => (p j).2) hw hk
      (show 0 < length p i/800 by positivity)
      (by linarith only [hd] : r*Real.sqrt s/400 ≤ length p i/800)
      (longShare_pos _ _ _).le i j true v hj
    exact h.trans (mul_le_mul (le_mul_of_one_le_left hp hh) (profile hs hu hn)
      (longShare_pos _ _ _).le (by positivity))
  have h := Ordered.Mixed.estimate hk X (fun j => (hw j).meas) (fun _ => 1)
    (fun _ => zero_le_one) (fun j => by rw [ENNReal.ofReal_one]; exact (hw j).bound)
  rw [Finset.prod_const_one,mul_one] at h
  have hw' : cumulantWeightSum ι ≤ Cluster.cost ι :=
    le_mul_of_one_le_left (cumulantWeightSum_nonneg _) (by simp)
  have he : 1 ≤ Real.exp 2 * cellProfile s r (length p i) (2*Fintype.card ι-1) := by
    unfold cellProfile
    rw [mul_add,← Real.exp_add]
    refine le_add_of_le_of_nonneg (Real.one_le_exp ?_) (by positivity)
    have hl := (div_le_iff₀ (by positivity : 0 < r*Real.sqrt s)).mpr
      (by linarith only [hd] : length p i ≤ 2*(r*Real.sqrt s))
    linarith only [hl]
  rw [mul_comm (Real.exp 2),mul_assoc]
  exact h.trans (hw'.trans (le_mul_of_one_le_right hp he))

theorem spatial (p : ι → Ends) (i : ι) (hn : Fintype.card ι ≤ 6)
    (hs : 0 < s) (hu : s ≤ 1) (hr : 1 ≤ r)
    (hk : Ordered.Mixed.Admissible k) {c : ι → ℝ}
    (hw : ∀ j, LongEntry W (X j) (k j) (p j) s r (c j)) :
    ‖uvOrderedCumulant ν₀ X‖ ≤ (∏ j, c j) * (Real.exp 2 * Cluster.cost ι) *
      cellProfile s r (length p i) (2*Fintype.card ι-1) := by
  have hp : ∀ j, 0 ≤ c j := fun j => (hw j).1
  choose Y hy hf using fun j => (hw j).2
  rw [uvOrderedCumulant_congr_ae _ _ hy,uvOrderedCumulant_mul_slots,norm_mul,norm_prod]
  have hc' (j : ι) : ‖(c j:ℂ)‖ = c j := by rw [Complex.norm_real,Real.norm_of_nonneg (hp _)]
  simp_rw [hc']
  rw [mul_assoc (∏ j, c j)]
  exact mul_le_mul_of_nonneg_left (price p i hn hs hu hr hk hf)
    (Finset.prod_nonneg fun j _ => hp j)

end LongEntry
end Warm
end Critical.Tangent.Cubic
