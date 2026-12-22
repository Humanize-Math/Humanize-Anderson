import PaperAlignment.PowerCrudePicker
import Critical.TangentSlotDrive
import Critical.TransitFrozenIntegral
import Critical.OriginVelocityInsert
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance localOutputFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance localOutputMS : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance localOutputBS : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


open Even.Pieces Alarm.OffBall.Collar

local notation "slotTape" => m.restoredTape W φ h.data.i s.grid j

local notation "ω₀" => Real.sqrt (s.grid.t (j+1))
local notation "cap₀" => m.reach ⌊A⌋₊ ω₀
local notation "cost₀" => m.cost s.grid ⌊A⌋₊ j
variable {z' : ℕ → Ω} {x : UnitTorus} {D' : Operator}

theorem match_layer (hm : matchOn j (slotTape z) (slotTape z') x (R + cost₀)) :
    AgreeOn (h.layer j z) (h.layer j z') x R := by
  intro u hu
  have he := h.match_potential hm (show Inside (u : UnitTorusL2) x R from hu)
  rw [h.potential,h.potential] at he
  rw [Screen.form,Screen.form,layer,layer,Sample.apply,Sample.apply,he]

theorem outputRate_local (hj : j < s.grid.k) (v : Input)
    (ha : AgreeOn (h.layer j z) (h.layer j z') x (R + cap₀))
    (hv : ∀ f, Inside f x (R + cap₀) → D f = D' f)
    (t : UnitTorus) (ht : dist t x ≤ R+2*ω₀) :
    h.outputRate j z v D t = h.outputRate j z' v D' t := by
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (Nat.le_floor (show ((1:ℕ):ℝ) ≤ A by push_cast;linarith only [s.large]))
  have hf : dist t x + m.C*(⌊A⌋₊:ℝ)*ω₀ ≤ R + cap₀ := by
    linarith only [ht,(m.room hn (Real.sqrt_pos.mpr (s.grid.pos (j+1)))).2]
  have h₀ : h.vector j z t = h.vector j z' t := funext fun _ =>
    (ha.shrink hf).reading _ _ _
  have h₁ : h.vectorRate j z v D t = h.vectorRate j z' v D' t := by
    funext i
    refine (ha.shrink hf).derivative (s.grid.pos _) (mul_pos (by norm_num) q.setup.pos)
      (h.decision_gap hj z) (h.decision_gap hj z') ?_ _
    intro u hu
    have hu' : Inside (u : UnitTorusL2) t (m.C*(⌊A⌋₊:ℝ)*ω₀) := hu
    have hf' : Inside (u : UnitTorusL2) x (R+cap₀) := by
      filter_upwards [hu'] with b hb he
      apply hb
      intro hi
      apply he
      change dist b x ≤ _
      change dist b t ≤ _ at hi
      linarith only [dist_triangle b t x,hf,hi]
    change (⟪kineticJet v.2.1 u + D u,(u:UnitTorusL2)⟫_ℂ).re =
      (⟪kineticJet v.2.1 u + D' u,(u:UnitTorusL2)⟫_ℂ).re
    rw [hv _ hf']
  rw [outputRate,outputRate,h₀,h₁]

theorem every_output_integrable (hj : j < s.grid.k) (z : ℕ → Ω) (v : Input) (D : Operator) :
    Integrable (fun y => h.outputRate j z v D y • m.d.sectionAt
      (Real.sqrt_pos.mpr (s.grid.pos (j+1))) y) volume := by
  have he : h.outputRate j z v D = h.frozenOutputRate j z v D := by
    funext x
    rw [outputRate,h.vector_sensor hj,h.vectorRate_sensor hj]
    rfl
  rw [he]
  exact h.frozen_integrable hj z v D

end Room
end Gauge
end Critical.Shield.Method.Vary
end
