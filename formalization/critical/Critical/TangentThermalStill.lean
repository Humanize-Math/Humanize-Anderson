import Critical.TangentThermalCalibrate
import Critical.TangentThermalDelivery
import Critical.TangentThermalStripCost
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalStillFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem Scalable.still (h : d.Scalable X H c)
    (hi : i ≤ endIndex) (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l)
    (hr : ReadySwitch s) (hβ : 1/β ≤ Real.exp A)
    (hp : (h₀).Port hl ht γ) (hn : Regime C N θ)
    (hil : indices i ≤ l) (hf : Room.Strip (s:=s) (indices i) l)
    (p : Ends) (E : Set (ℕ → Ω))
    (he : ∀ z ∉ E, ∀ x, x = p.1 ∨ x = p.2 → (h₀).Quiet l 1 x z) :
    let a := (h₀).contact hl ht
    Capped ν₀ 8 (Eᶜ.indicator (d.testedMark X hi hl ht p -
      ((h₀).safe l).indicator (d.stamp hi X a p))) (stripAllowance A c γ*H) := by
  intro a
  let v := forward (r₀) w.2.1.2.1 X
  have hs := s.scheduled d.fit d.small hi
  have hh := d.supplied_align hi X hn hl hil hf
  obtain ⟨Y,hY,hy⟩ := h.supplied hi hl
  obtain ⟨Z,hZ,hz⟩ := h.supplied hi hs.bound
  change ∀ᵐ z ∂ν₀, ‖d.supplied X hi (indices i) z‖ ≤ Z z at hz
  rw [d.supplied_level] at hz
  let L := Real.exp (c*A)*H
  have hk : ‖Trajectory.Body.kinetic v.2.1‖ ≤ L :=
    (norm_snd_le v.2.1.2).trans ((norm_snd_le v.2.1).trans
      ((norm_fst_le v.2).trans ((norm_snd_le v).trans h.1)))
  have hp' : 0 ≤ L := (norm_nonneg _).trans hk
  let F := fun z => L+(Y z+Z z)
  have hc : Bound ν₀ 8 F (5*Real.exp (c*A)*H) :=
    ((Bound.constant (x:=L) (Real.norm_of_nonneg hp').le).add (hY.add hZ (by decide))
      (by decide)).mono (by unfold L; linarith)
  rw [stripAllowance,mul_assoc _ (5*Real.exp (c*A))]
  refine hc.capped.weighted (by positivity) ?_
  filter_upwards [hh,hy,hz] with z h₁ h₂ h₃
  by_cases h : z ∈ E
  · rw [Set.indicator_of_not_mem (show z ∉ Eᶜ from fun h' => h' h),norm_zero]
    positivity
  have hx := he z h p.1 (.inl rfl)
  have hy' := he z h p.2 (.inr rfl)
  rw [Set.indicator_of_mem (Set.mem_compl h),Pi.sub_apply]
  by_cases h' : z ∈ (h₀).safe l
  · rw [Set.indicator_of_mem h']
    have hv := hp.stable hs.bound hs.arc hr hβ hil hf v.2.1 (d.force hi hi X)
      (d.supplied X hi l) (d.current hi hi X) z (d.current_eq hi hi X z) p hx hy'
      (h₁ h' p.2 hy')
    simp only [testedMark,Shot.keptMark,Set.indicator_of_mem h']
    exact hv.trans (mul_le_mul_of_nonneg_left
      ((add_le_add hk (add_le_add h₂ h₃)).trans (le_abs_self (F z))) (by positivity))
  simp only [testedMark,Shot.keptMark,Set.indicator_of_not_mem h',sub_zero,norm_zero]
  positivity

end Board
end Gauge
end Critical.Shield.Method.Vary
