import Critical.SpatialRestartSwitchMixed
import Critical.SpatialRestartSwitchFar



noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance switchHeaderNearFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance switchHeaderNearProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {r d b C A B g H : ℝ} {n : ℕ} {u : ℂ}
open scoped ENNReal

open Shield.Alarm.OffBall Shield.Method
variable {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {ι : Type} {x y : ι → UnitTorus} {R δ : ℝ} {ε : ℝ → ℝ}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Cluster
variable [Fintype ι] [DecidableEq ι] {σ : ℝ}

/-- Two moments of one change, with its gain charged only at the lower order. -/
structure TurnMoments (μ : Measure Ω) (X Y : Ω → ℂ) (p q : ℕ) (B δ : ℝ) : Prop where
  first : AEStronglyMeasurable X μ
  second : AEStronglyMeasurable Y μ
  base : eLpNorm Y p μ ≤ ENNReal.ofReal B
  full : eLpNorm (X - Y) p μ ≤ ENNReal.ofReal B
  small : eLpNorm (X - Y) q μ ≤ ENNReal.ofReal (δ*B)

structure SwitchSlot (μ : Measure Ω) (X Y : Slot Ω) (s t σ : ℝ) : Prop where
  base : TurnMoments μ X.value Y.value 8 3 (3/s^3) (Real.exp (-(3*t/2)))
  deriv : TurnMoments μ X.tangent Y.tangent 4 2 (σ*Real.exp t*(3/s^3)) (Real.exp (-(3*t/2)))

def nearFee (ι : Type) [Fintype ι] [DecidableEq ι] :=
  (Fintype.card (ι → Bool) : ℝ)*cumulantWeightSum ι*3^Fintype.card ι

theorem nearFee_nonneg (ι : Type) [Fintype ι] [DecidableEq ι] : 0 ≤ nearFee ι := by
  have hh := cumulantWeightSum_nonneg ι
  unfold nearFee
  positivity

namespace SwitchSlot
variable [IsProbabilityMeasure μ] {X Y : ι → Slot Ω}
  (h : ∀ i, SwitchSlot μ (X i) (Y i) s t σ) (hn : Fintype.card ι ≤ 5) (hs : 0 < s)
include h hn hs

theorem raw (ht : 0 ≤ t) :
    ‖Ordered.raw μ X - Ordered.raw μ Y‖ ≤
      nearFee ι * (1/s^3)^Fintype.card ι * Real.exp (-t/2) := by
  have he := Ordered.Mixed.one_discount (q:=fun _ => 3)
    (Ordered.Mixed.eight (hn.trans (by decide))) (Ordered.Mixed.plain_drop hn)
    (fun i => (X i).value) (fun i => (Y i).value)
    (fun i => (h i).base.first) (fun i => (h i).base.second)
    (B:=fun _ => 3/s^3) (fun _ => by positivity) (δ:=Real.exp (-(3*t/2))) (by positivity)
    (fun i => (h i).base.base) (fun i => (h i).base.full) (fun i => (h i).base.small)
  rw [Finset.prod_const, Finset.card_univ] at he
  refine he.trans ?_
  have hd := Real.exp_le_exp.mpr (show -(3*t/2) ≤ -t/2 by linarith only [ht])
  have hc := cumulantWeightSum_nonneg ι
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hd (by positivity)) hc) (by positivity)).trans_eq ?_
  unfold nearFee
  rw [show 3/s^3 = 3*(1/s^3) by ring,mul_pow]
  ring

theorem mark (hσ : 0 ≤ σ) (l : ι) :
    ‖Ordered.markedAt μ X l - Ordered.markedAt μ Y l‖ ≤
      nearFee ι * (1/s^3)^Fintype.card ι * Real.exp (-t/2) * σ := by
  let c := fun j => if j = l then σ*Real.exp t*(3/s^3) else 3/s^3
  let f := fun (V : ι → Slot Ω) j => if j = l then (V j).tangent else (V j).value
  have hx (j) : TurnMoments μ (f X j) (f Y j) (Ordered.Mixed.choose l j)
      (Ordered.Mixed.lower l j) (c j) (Real.exp (-(3*t/2))) := by
    by_cases hj : j = l
    · simp only [f,c,Ordered.Mixed.choose,Ordered.Mixed.lower,if_pos hj]
      exact (h j).deriv
    simp only [f,c,Ordered.Mixed.choose,Ordered.Mixed.lower,if_neg hj]
    exact (h j).base
  have he := Ordered.Mixed.one_discount (q:=Ordered.Mixed.lower l)
    (Ordered.Mixed.marked (hn.trans (by decide)) l) (Ordered.Mixed.marked_drop hn l)
    (f X) (f Y) (fun i => (hx i).first) (fun i => (hx i).second)
    (B:=c) (fun i => by unfold c; split <;> positivity)
    (δ:=Real.exp (-(3*t/2))) (by positivity)
    (fun i => (hx i).base) (fun i => (hx i).full) (fun i => (hx i).small)
  have hc : ∏ j, c j = σ*Real.exp t*(3/s^3)^Fintype.card ι := by
    rw [← Finset.card_univ, ← Finset.prod_const,← Finset.mul_prod_erase Finset.univ c
      (Finset.mem_univ l),← Finset.mul_prod_erase Finset.univ (fun _ => 3/s^3)
      (Finset.mem_univ l),show c l = σ*Real.exp t*(3/s^3) from if_pos rfl,mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun j hj => if_neg (Finset.ne_of_mem_erase hj)
  refine he.trans_eq ?_
  rw [hc,nearFee,show 3/s^3 = 3*(1/s^3) by ring,mul_pow,
    show -t/2 = -(3*t/2)+t by ring,Real.exp_add]
  ring

theorem linear (hσ : 0 ≤ σ) :
    ‖Ordered.linear μ X - Ordered.linear μ Y‖ ≤
      Fintype.card ι * (nearFee ι * (1/s^3)^Fintype.card ι * Real.exp (-t/2) * σ) := by
  rw [Ordered.linear,Ordered.linear,←Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ => mark h hn hs hσ l).trans_eq ?_)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]

end SwitchSlot
end Warm
end Critical.Tangent.Cubic

