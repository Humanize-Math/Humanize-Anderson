import Critical.AlarmPairShift
import Critical.AlarmPairBill
import Critical.AlarmPairTransfer
import Critical.AlarmScaleLower

/-! The projected pair error is bounded on every prefix. The moving
window avoids integrating an order-three velocity over the full run. -/
noncomputable section
namespace Critical.Shield.Alarm.Visit.Retained
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance pairGapFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 810000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {K e z₁ c : ℝ} {r : v.Retained} {j : ℕ} {x y : ℝ}

local notation "μ₀" => (law P : Measure (Space Ω))
local notation "N₀" => v.p.i.length
local notation "R" => r.logRadius

open Force.PairHeat

def Stored (r : v.Retained) (γ : ℝ) : Prop :=
  ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    Force.Price γ (Real.exp x) (Force.tiny N₀^508) (cleared μ₀ (r.field j x) x)

theorem Stored.remaining (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) {γ : ℝ} (hg : 0 < γ) :
    ∀ᶠ l in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : v.Retained),
      v.p.Origin W φ L B → v.p.i.length = l → r.Stored γ →
      r.Glide (Force.tiny l^760) (Force.tiny l^1800) → r.Remainder := by
  obtain ⟨C,hC,hc⟩ := decay hg
  filter_upwards [window_price q.setup.loss.pos.le hC,eventually_ge_atTop (1:ℝ)] with l hp hl
  intro s v r ho he hs h j hj y hy
  subst l
  let a := r.logRadius 0
  let N := v.p.i.length
  have ha := (r.before hj).trans hy.1
  let t := windowStart N a y
  have ht : t ∈ Icc a y := (time_lookback hl ha).1
  have hcount : (j:ℝ) ≤ q.setup.loss.K*N :=
    (Nat.cast_le.mpr ((hj.trans r.prior).trans v.inside.le)).trans
      (v.p.r.count.trans (mul_le_mul_of_nonneg_left ho.start.low q.setup.loss.pos.le))
  rw [Force.pair_cost_zero]
  let S := ∫ z, ‖cleared (law P : Measure (Space Ω)) (r.field j y) y z‖
  have hS : S ≤ Force.tiny N^508 := ordinary (hs j hj y hy) hg (Real.exp_pos _)
  apply hp ha hcount hS
  obtain ⟨i,hi,hu,hcost⟩ := h.cross ho hj hy ht
  have hf := r.inputs ho hj hy
  have hu' := r.inputs ho (hi.trans hj) hu
  have hw : Real.exp y ≤ 1 := by
    have hh := (OffBall.Source.interval m r hj hy).2.trans
      (v.p.r.unit _ ((hj.trans r.prior).trans_lt v.inside))
    exact le_of_sq_le_sq (by rw [one_pow]; exact hh) zero_le_one
  exact (advance (law P : Measure (Space Ω)) hf hu' ht.2).trans (add_le_add
    (hc hu' ht.2 hw (hs i (hi.trans hj) t hu))
    (mul_le_mul_of_nonneg_left hcost (by norm_num)))

end Critical.Shield.Alarm.Visit.Retained
