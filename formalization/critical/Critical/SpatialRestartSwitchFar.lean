import Critical.TransitArcScalarSurface



noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance switchHeaderFarFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance switchHeaderFarProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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

theorem switch_far (p : ι → Ends) (i : ι) (hn : Fintype.card ι ≤ 5) (hd : 0 < length p i) :
    ∃ j : ι, ∃ v : Bool, Slots.span ι * (length p i / 640) ≤
      dist (p i).1 (if v then (p j).1 else (p j).2) := by
  by_contra! h
  have hm : (Fintype.card ι : ℝ) ≤ 5 := by exact_mod_cast hn
  have hs : Slots.span ι ≤ 60 := by
    unfold Slots.span
    linarith only [hm]
  have hb (j) : legs (p i).1 (p j) ≤ 120*(length p i / 640) := by
    have hu := h j true
    have hv := h j false
    simp only [if_true,Bool.false_eq_true,if_false] at hu hv
    unfold legs
    linarith only [hu,hv,mul_le_mul_of_nonneg_right hs (show 0 ≤ length p i / 640 by positivity)]
  have he : length p i ≤ ∑ _j : ι, 120*(length p i / 640) :=
    Finset.sum_le_sum fun j _ => hb j
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at he
  linarith only [he,hd,mul_le_mul_of_nonneg_right hm
    (show 0 ≤ 120*(length p i / 640) by positivity)]


theorem switch_profile (hs : 0 < s) (hu : s ≤ 1) (hr : 1 ≤ r)
    (hn : Fintype.card ι ≤ 5) (ht : 8 ≤ t) (ha : s ≤ Real.exp (-t))
    (hd : t/4*(r*Real.sqrt s) ≤ d) :
    longShare s r (d/640) ≤ Real.exp (-t/16)*cellProfile s r d (2*Fintype.card ι-1) := by
  let k := 2*Fintype.card ι-1
  have hh : 1+2*k ≤ 22 := by unfold k; omega
  have hr' := zero_lt_one.trans_le hr
  have hl := (le_div_iff₀ (by positivity : 0 < r*Real.sqrt s)).mpr hd
  refine (div_le_self (show 0 ≤ Real.exp (-(2/r*(400*(d/640)/Real.sqrt s)))+s^22 by positivity)
    wireCost_large).trans ?_
  rw [cellProfile,mul_add,←Real.exp_add,←pow_mul]
  refine add_le_add (Real.exp_le_exp.mpr ?_) ?_
  · rw [show 2/r*(400*(d/640)/Real.sqrt s) = 5/4*(d/(r*Real.sqrt s)) by ring]
    linarith only [hl]
  refine (pow_le_pow_of_le_one hs.le hu hh).trans ?_
  rw [pow_add,pow_one]
  exact mul_le_mul_of_nonneg_right (ha.trans (Real.exp_le_exp.mpr (by linarith only [ht])))
    (pow_nonneg hs.le _)

/-- Five-slot tests have a strict margin in the cluster diameter, giving
exponential gain while retaining the whole spatial integration profile. -/
theorem switch_price (p : ι → Ends) (i : ι) (hn : Fintype.card ι ≤ 5)
    (hs : 0 < s) (hu : s ≤ 1) (hr : 1 ≤ r) (ht : 8 ≤ t) (ha : s ≤ Real.exp (-t))
    (hd : t/4*(r*Real.sqrt s) ≤ length p i)
    (hk : Ordered.Mixed.Admissible k)
    (hw : ∀ j, Cable W (X j) (k j) (p j) (r*Real.sqrt s/400) (longShare s r)) :
    ‖uvOrderedCumulant ν₀ X‖ ≤ Cluster.cost ι * (Real.exp (-t/16)*
      cellProfile s r (length p i) (2*Fintype.card ι-1)) := by
  have hr' := zero_lt_one.trans_le hr
  have ht' : 0 < t := by linarith only [ht]
  have hd' := lt_of_lt_of_le (by positivity : 0 < t/4*(r*Real.sqrt s)) hd
  obtain ⟨j,v,hj⟩ := switch_far p i hn hd'
  have h := Cable.distant (x:=fun j => (p j).1) (y:=fun j => (p j).2) hw hk
    (show 0 < length p i/640 by positivity)
    (show r*Real.sqrt s/400 ≤ length p i/640 by
      linarith only [hd,mul_le_mul_of_nonneg_right ht (show 0 ≤ r*Real.sqrt s by positivity),
        show 0 < r*Real.sqrt s by positivity])
    (longShare_pos _ _ _).le i j true v hj
  exact h.trans (mul_le_mul_of_nonneg_left (switch_profile hs hu hr hn ht ha hd) (cost_nonneg ι))

theorem switch_spatial (p : ι → Ends) (i : ι) (hn : Fintype.card ι ≤ 5)
    (hs : 0 < s) (hu : s ≤ 1) (hr : 1 ≤ r) (ht : 8 ≤ t) (ha : s ≤ Real.exp (-t))
    (hd : t/4*(r*Real.sqrt s) ≤ length p i)
    (hk : Ordered.Mixed.Admissible k) {c : ι → ℝ}
    (hw : ∀ j, LongEntry W (X j) (k j) (p j) s r (c j)) :
    ‖uvOrderedCumulant ν₀ X‖ ≤ (∏ j, c j) * Cluster.cost ι * (Real.exp (-t/16)*
      cellProfile s r (length p i) (2*Fintype.card ι-1)) := by
  have hp : ∀ j, 0 ≤ c j := fun j => (hw j).1
  choose Y hy hf using fun j => (hw j).2
  rw [uvOrderedCumulant_congr_ae _ _ hy,uvOrderedCumulant_mul_slots,norm_mul,norm_prod]
  have hc' (j : ι) : ‖(c j:ℂ)‖ = c j := by rw [Complex.norm_real,Real.norm_of_nonneg (hp _)]
  simp_rw [hc']
  rw [mul_assoc (∏ j, c j)]
  exact mul_le_mul_of_nonneg_left (switch_price p i hn hs hu hr ht ha hd hk hf)
    (Finset.prod_nonneg fun j _ => hp j)

end LongEntry

end Warm
end Critical.Tangent.Cubic

