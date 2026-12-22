import Critical.TangentThermalSilent
import Critical.TangentThermalAllowance
import Critical.TangentThermalWindows
import Critical.AnnulusEvenUniform
import Critical.TangentFlowSpacePairBoard
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalPaidFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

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


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator
variable {d} {c γ : ℝ} {i l : ℕ}

theorem Scalable.calibrated (h : d.Scalable X H c)
    (hi : i ≤ endIndex) (hl : l ≤ s.grid.k) :
    let r := d.motion hi X
    let a := Shot.factor A (r₀) w.2.1.2.1 X
    let v := forward (r₀) w.2.1.2.1 X
    Capped ν₀ 4 ((h₀).correctedJet (r.response l) a l v) (2*(Real.exp (c*A)*H)) := by
  intro r a v
  obtain ⟨Y,hY,hy⟩ := (h.2.1 l hl).sub (h.2.2 hi l hl) (by decide)
  rw [two_mul]
  refine ⟨Y,hY.limit (by decide),?_⟩
  have he (T : Op) : (a:ℂ) • T = a • T := by
    refine ContinuousLinearMap.ext fun f => ?_
    simp only [ContinuousLinearMap.smul_apply,Complex.coe_smul]
  filter_upwards [hy] with z hz
  rw [Room.correctedJet,he]
  exact hz

theorem Scalable.quiet_price (h : d.Scalable X H c)
    (hi : i ≤ endIndex) {hl : l < s.grid.k}
    (hr : ReadySwitch s) (hβ : 1/β ≤ Real.exp A)
    (hp : (h₀).MarkedPanel hl γ)
    (hoff : (d.motion hi X).off (l+1))
    (p : Ends) (E : Set (ℕ → Ω))
    (he : ∀ z ∉ E, z ∈ (h₀).safe (l+1) ∧ (h₀).Quiet (l+1) 0 p.1 z ∧
      (h₀).Quiet (l+1) 0 p.2 z) :
    let r := d.motion hi X
    let a := Shot.factor A (r₀) w.2.1.2.1 X
    let v := forward (r₀) w.2.1.2.1 X
    let U := (h₀).adjustedForm (r.response l) a hl.le (s.grid.arc_right l) v
    let V := (h₀).adjustedForm (r.response (l+1)) a hl (s.grid.arc_left (l+1)) v
    Capped ν₀ 4 (Eᶜ.indicator ((V (Cubic.Warm.sample p)).tangent - (U (Cubic.Warm.sample p)).tangent))
      (markedAllowance A c γ*H) := by
  intro r a v U V
  have hh := r.aligned a d.room hl (by linarith only [s.large]) hoff v
  obtain ⟨Y,hY,hy⟩ := h.calibrated hi hl
  obtain ⟨Z,hZ,hz⟩ := h.calibrated hi hl.le
  let L := Real.exp (c*A)*H
  have hk : ‖Trajectory.Body.kinetic v.2.1‖ ≤ L :=
    (norm_snd_le v.2.1.2).trans ((norm_snd_le v.2.1).trans
      ((norm_fst_le v.2).trans ((norm_snd_le v).trans h.1)))
  have hp' : 0 ≤ L := (norm_nonneg _).trans hk
  let F := fun z => L+(Y z+Z z)
  have hc : Bound ν₀ 4 F (5*Real.exp (c*A)*H) :=
    ((Bound.constant (x:=L) (Real.norm_of_nonneg hp').le).add (hY.add hZ (by decide))
      (by decide)).mono (by unfold L; linarith)
  rw [markedAllowance,mul_assoc _ (5*Real.exp (c*A))]
  refine hc.capped.weighted (by positivity) ?_
  filter_upwards [hh,hy,hz] with z h₁ h₂ h₃
  by_cases h : z ∈ E
  · rw [Set.indicator_of_not_mem (show z ∉ Eᶜ from fun h' => h' h),norm_zero]
    positivity
  obtain ⟨hs,hx,hv⟩ := he z h
  rw [Set.indicator_of_mem (Set.mem_compl h),Pi.sub_apply]
  refine (hp.jump _ _ _ _ hr hβ p hx hv hs (h₁ hs)).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact (add_le_add hk (add_le_add h₂ h₃)).trans (le_abs_self (F z))

end Board
end Gauge
end Critical.Shield.Method.Vary

