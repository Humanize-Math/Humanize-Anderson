import Critical.SpatialRestartSwitchNear



noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance switchHeaderSurfaceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance switchHeaderSurfaceProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

open Shield.Alarm.OffBall Shield.Method
variable {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {ι : Type} {x y : ι → UnitTorus} {R δ : ℝ} {ε : ℝ → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Cluster

namespace Surface
variable [Fintype ι] [DecidableEq ι] {U : Tap → Slot (ℕ → Ω)}
variable (h : Surface W U s r g H) (hc : Warm.CellBudget s r C) (hn : Fintype.card ι ≤ 5)
    (hτ : 8 ≤ t) (ha : s ≤ Real.exp (-t)) (z : ι → Ends) (i : ι)
    (hd : t/4*(r*Real.sqrt s) ≤ LongEntry.length z i)
include h hc hn hτ ha hd

omit [DecidableEq ι] in
theorem distant_raw :
    ‖Ordered.raw ν₀ (fun j => U (sample (z j)))‖ ≤
      g^Fintype.card ι * Cluster.cost ι * (Real.exp (-t/16)*
        cellProfile s r (LongEntry.length z i) (2*Fintype.card ι-1)) := by
  have he := LongEntry.switch_spatial z i hn hc.positive hc.small hc.large hτ ha hd
    (Ordered.Mixed.eight (hn.trans (by decide))) (c:=fun _ => g) (fun j => h.plain (z j))
  rw [Finset.prod_const, Finset.card_univ] at he
  exact he

theorem distant_linear :
    ‖Ordered.linear ν₀ (fun j => U (sample (z j)))‖ ≤
      (Fintype.card ι:ℝ)*(H*g^(Fintype.card ι-1)) * Cluster.cost ι * (Real.exp (-t/16)*
        cellProfile s r (LongEntry.length z i) (2*Fintype.card ι-1)) := by
  obtain ⟨T,ht,hy,heq⟩ := h.marked
  rw [heq z,Ordered.linear]
  let R := H*g^(Fintype.card ι-1) * Cluster.cost ι * (Real.exp (-t/16)*
    cellProfile s r (LongEntry.length z i) (2*Fintype.card ι-1))
  have hc' (l : ι) : ‖Ordered.markedAt ν₀ (fun j => T (z j)) l‖ ≤ R := by
    let c := fun j => if j = l then H else g
    let X := fun j => if j = l then (T (z j)).tangent else (T (z j)).value
    have hx (j) : LongEntry W (X j) (Ordered.Mixed.choose l j) (z j) s r (c j) := by
      by_cases hj : j = l
      · simp only [X,c,Ordered.Mixed.choose,if_pos hj]
        exact hy _
      simp only [X,c,Ordered.Mixed.choose,if_neg hj,← ht]
      exact h.plain _
    have he := LongEntry.switch_spatial z i hn hc.positive hc.small hc.large hτ ha hd
      (Ordered.Mixed.marked (hn.trans (by decide)) l) hx
    have hu : ∏ j, c j = H*g^(Fintype.card ι-1) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l),show c l = H from if_pos rfl]
      have hk : ∏ j ∈ Finset.univ.erase l, c j = ∏ _j ∈ Finset.univ.erase l, g :=
        Finset.prod_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)
      rw [hk,Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ l),Finset.card_univ]
    rw [hu] at he
    exact he
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ => hc' l).trans_eq ?_)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  unfold R
  ring


end Surface

variable [Fintype ι] [DecidableEq ι] {U V : Tap → Slot (ℕ → Ω)} {σ N : ℝ}

/-- The two calibrations at one physical insertion may be chosen
independently of the calibrations supplying the spatial tails. -/
structure MatchedPair (μ : Measure Ω) (U V : Tap → Slot Ω) (s t σ : ℝ) : Prop where
  matchSlots : ∃ X Y : Ends → Slot Ω, (∀ z, SwitchSlot μ (X z) (Y z) s t σ) ∧
    (∀ z, (U (sample z)).value = (X z).value) ∧
    (∀ z, (V (sample z)).value = (Y z).value) ∧
    ∀ {α : Type} [Fintype α] [DecidableEq α] (z : α → Ends),
      Ordered.linear μ (fun j => U (sample (z j))) = Ordered.linear μ (fun j => X (z j)) ∧
      Ordered.linear μ (fun j => V (sample (z j))) = Ordered.linear μ (fun j => Y (z j))

def switchCost (ι : Type) [Fintype ι] [DecidableEq ι] := nearFee ι + 2 * Cluster.cost ι

theorem switchCost_nonneg (ι : Type) [Fintype ι] [DecidableEq ι] : 0 ≤ switchCost ι :=
  add_nonneg (nearFee_nonneg _) (mul_nonneg (by norm_num) (Cluster.cost_nonneg _))

theorem near_profile (hs : 0 < s) (hr : 1 ≤ r) (ht : 0 ≤ t)
    (hd : d ≤ t/4*(r*Real.sqrt s)) (k : ℕ) :
    Real.exp (-t/2) ≤ Real.exp (-t/16) * cellProfile s r d k := by
  have hr' := zero_lt_one.trans_le hr
  have h := (div_le_iff₀ (by positivity : 0 < r*Real.sqrt s)).mpr hd
  rw [cellProfile,mul_add,←Real.exp_add]
  exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (by linarith only [h,ht])) (by positivity)

theorem switch_profile_cost (a w X Y : ℝ) (hw : 0 ≤ w) (ha : 0 ≤ a)
    (hx : X ≤ a) (hy : Y ≤ a) :
    X * Cluster.cost ι * w + Y * Cluster.cost ι * w ≤
      (nearFee ι + 2 * Cluster.cost ι)*a*w := by
  have h := Cluster.cost_nonneg ι
  have h₀ := nearFee_nonneg ι
  have h' := mul_le_mul_of_nonneg_right (add_le_add hx hy) (mul_nonneg h hw)
  nlinarith only [h',mul_nonneg (mul_nonneg h₀ ha) hw]

end Warm
end Critical.Tangent.Cubic

