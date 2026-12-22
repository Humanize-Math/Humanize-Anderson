import PaperAlignment.PowerCrudeMask
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance localJetInductFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance localJetInductMS : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance localJetInductBS : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


open Even.Pieces Alarm.OffBall.Collar

local notation "slotTape" => m.restoredTape W φ h.data.i s.grid j

local notation "ω₀" => Real.sqrt (s.grid.t (j+1))
local notation "cap₀" => m.reach ⌊A⌋₊ ω₀
local notation "cost₀" => m.cost s.grid ⌊A⌋₊ j
variable {z' : ℕ → Ω} {x : UnitTorus} {D' : Operator}



theorem jet_match (v : Input) (hj : j ≤ s.grid.k)
    (hm : matchOn j (slotTape z) (slotTape z') x (R+cost₀))
    (hf : ∀ t, dist t x ≤ R+cost₀ → h.rawJet v s.surface z t = h.rawJet v s.surface z' t) :
    ∀ f, Inside f x R → h.jet v s.surface j z f = h.jet v s.surface j z' f := by
  induction j generalizing R with
  | zero =>
    simp only [Method.cost,Finset.range_zero,Finset.sum_empty,add_zero] at hf
    intro f hi
    let u := v.2.1.1 • (1:Field) - h.rawJet v s.surface z
    let u' := v.2.1.1 • (1:Field) - h.rawJet v s.surface z'
    change torusMultiplication u f = torusMultiplication u' f
    apply Lp.ext
    filter_upwards [hi,torusMultiplication_coe u f,torusMultiplication_coe u' f] with t ht hu hu'
    rw [hu,hu']
    by_cases htx : dist t x ≤ R
    · simp only [u,u',ContinuousMap.sub_apply,hf t htx]
    rw [ht htx,mul_zero,mul_zero]
  | succ i ih =>
    let r := Real.sqrt (s.grid.t (i+1))
    let d := m.reach ⌊A⌋₊ r
    have hn : 1 ≤ (⌊A⌋₊:ℝ) := by
      exact_mod_cast (Nat.le_floor (show ((1:ℕ):ℝ) ≤ A by push_cast;linarith only [s.large]))
    have hr : 0 < r := Real.sqrt_pos.mpr (s.grid.pos _)
    have hd : r ≤ d := m.reach_large hn hr
    have he : R + m.cost s.grid ⌊A⌋₊ (i+1) = R+d + m.cost s.grid ⌊A⌋₊ i := by
      rw [m.cost_step]; unfold d r; ring
    rw [he] at hm hf
    have hu : matchOn i (m.restoredTape W φ h.data.i s.grid i z)
        (m.restoredTape W φ h.data.i s.grid i z') x (R+d + m.cost s.grid ⌊A⌋₊ i) :=
      fun l t ht => hm l.castSucc t ht
    have hg := ih (Nat.le_of_succ_le hj) hu hf
    have ha := h.match_layer hu
    intro f hfx
    let Q := fun u => h.maskRate i u v (h.jet v s.surface i u)
    have hh : s.update i (Q z - Q z') f = 0 := by
      apply (insert_support s i _ hfx).2
      intro t ht
      change dist t x ≤ R+r at ht
      rw [ContinuousMap.sub_apply,sub_eq_zero]
      refine h.maskRate_local hj v ha hg t ht ?_
      have hc : 0 ≤ m.cost s.grid ⌊A⌋₊ i := Finset.sum_nonneg fun l _ =>
        (Real.sqrt_nonneg _).trans (m.reach_large hn (Real.sqrt_pos.mpr (s.grid.pos (l+1))))
      have hl := hm ⟨i+1,by omega⟩ t (by change dist t x ≤ _; linarith only [ht,hd,hc])
      rw [Method.input,Method.input,aux_apply,aux_apply]
      exact congrArg (fun y : ℝ => (⌊A⌋₊:ℝ)⁻¹*r^2*y) hl
    rw [map_sub,ContinuousLinearMap.sub_apply,sub_eq_zero] at hh
    change h.jet v s.surface i z f + s.update i (Q z) f =
      h.jet v s.surface i z' f + s.update i (Q z') f
    rw [hh,hg f (hfx.mono (by linarith only [hd,hr]))]

end Room
end Gauge
end Critical.Shield.Method.Vary
end
