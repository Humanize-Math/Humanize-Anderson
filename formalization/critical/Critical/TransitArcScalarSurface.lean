import Critical.TangentFlowWarmCosts
import Critical.TransitArcScalarTransfer
import Critical.TransitArcScalarExponents


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovMixedSurfaceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance ovMixedSurfaceProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

open Shield.Alarm.OffBall Shield.Method
variable {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {ι : Type} {x y : ι → UnitTorus} {R δ : ℝ} {ε : ℝ → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

open Cluster
variable [Fintype ι] [DecidableEq ι] {U : Tap → Slot (ℕ → Ω)}

structure Surface (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (U : Tap → Slot (ℕ → Ω)) (s r g H : ℝ) : Prop where
  meas : Line (E:=Fiber) (Seed.product P : Measure (ℕ → Ω)) U
  plain : ∀ p : Ends, LongEntry W (U (sample p)).value 8 p s r g
  marked : ∃ T : Ends → Slot (ℕ → Ω),
    (∀ p : Ends, (U (sample p)).value = (T p).value) ∧
    (∀ p : Ends, LongEntry W (T p).tangent 4 p s r H) ∧
    ∀ {α : Type} [Fintype α] [DecidableEq α] (z : α → Ends),
      Ordered.linear (Seed.product P : Measure (ℕ → Ω)) (fun j => U (sample (z j))) =
        Ordered.linear (Seed.product P : Measure (ℕ → Ω)) (fun j => T (z j))

def areaCharge (ι : Type) [Fintype ι] (s C : ℝ) :=
  Real.exp 2 * Cluster.cost ι * (C*s^2)^(2*Fintype.card ι-1)

namespace Surface
variable (h : Surface W U s r g H) (hc : Warm.CellBudget s r C) (hn : Fintype.card ι ≤ 6)
include h hc hn

theorem plain_estimate (i : ι) (p q : ι → I) :
    ‖Ordered.raw ν₀ (Ordered.nodes (bands U) p q)‖ ≤
      g^Fintype.card ι * areaCharge ι s C := by
  have hh : 0 ≤ g := (h.plain 0).1
  have hv := Cluster.cost_nonneg ι
  rw [areaCharge,← mul_assoc]
  refine (Ordered.plain_separate h.meas).transfer hc (by positivity) i ?_ p q
  intro z
  have he := LongEntry.spatial z i hn hc.positive hc.small hc.large
    (Ordered.Mixed.eight hn) (c:=fun _ => g) (fun j => h.plain (z j))
  rw [Finset.prod_const, Finset.card_univ] at he
  exact he

theorem first_estimate (i : ι) (p q : ι → I) :
    ‖Ordered.linear ν₀ (Ordered.nodes (bands U) p q)‖ ≤
      Fintype.card ι * (H*g^(Fintype.card ι-1) * areaCharge ι s C) := by
  obtain ⟨T,ht,hy,heq⟩ := h.marked
  have hh : 0 ≤ g := (h.plain 0).1
  have hd : 0 ≤ H := (hy 0).1
  have hv := Cluster.cost_nonneg ι
  have sep : Ordered.Separate (fun v : ι → Tap => Ordered.linear ν₀ (fun j => U (v j))) := by
    intro l v
    exact Ordered.represented_add (f:=fun i u =>
      Ordered.markedAt ν₀ (fun j => U (Function.update v l u j)) i)
      Finset.univ (fun i => Ordered.marked_separate h.meas i l v)
  rw [areaCharge,← mul_assoc (H*g^_),← mul_assoc (Fintype.card ι : ℝ)]
  refine sep.transfer hc (by positivity) i ?_ p q
  intro z
  rw [heq z,Ordered.linear]
  let R := H*g^(Fintype.card ι-1) * (Real.exp 2 * Cluster.cost ι) *
    cellProfile s r (LongEntry.length z i) (2*Fintype.card ι-1)
  have hc' (l : ι) : ‖Ordered.markedAt ν₀ (fun j => T (z j)) l‖ ≤ R := by
    let c := fun j => if j = l then H else g
    let X := fun j => if j = l then (T (z j)).tangent else (T (z j)).value
    have hx (j) : LongEntry W (X j) (Ordered.Mixed.choose l j) (z j) s r (c j) := by
      by_cases hj : j = l
      · simp only [X,c,Ordered.Mixed.choose,if_pos hj]
        exact hy _
      simp only [X,c,Ordered.Mixed.choose,if_neg hj,← ht]
      exact h.plain _
    have he := LongEntry.spatial z i hn hc.positive hc.small hc.large
      (Ordered.Mixed.marked hn l) hx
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
end Warm
end Critical.Tangent.Cubic
