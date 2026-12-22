import Critical.SpatialRestartMacroWide
import Critical.TangentDuoField

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartMacroPairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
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



variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance macroPairSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance macroPairBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)
local notation "B₀" => 1024*(Real.exp A^39)^11*Real.sqrt (Room.leak A γ)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem terminal_distant (hi : i < s.grid.k) (ht : t ∈ s.grid.arc i)
    (hscale : h.RingScale hi.le ht γ L) {z : ℕ → Ω}
    (hreach : Reach s i (h.correctedJet U a i v z)) (hfar : 32769*(w₀) < dist p.1 p.2) :
    ‖h.terminalLive hi.le ht v U a p z‖ ≤
      (B₀)*(‖kinetic v.2.1‖+‖h.correctedJet U a i v z‖) := by
  let V := h.correctedJet U a i v z
  have hn := zero_le_one.trans hscale.large
  have hr : (t₀) ≤ 2*(w₀) := hscale.delay
  unfold terminalLive
  rw [norm_neg]
  refine (Shot.relative_far v.2.1 V hscale.positive hscale.short hscale.large
    hscale.budget hscale.unit (hscale.side z p.1) (hscale.side z p.2) hfar ?_).trans ?_
  · intro u v hu hv
    have hh : (w₀)+(t₀)+(w₀) < dist p.2 p.1 := by
      rw [dist_comm];linarith only [hfar,hr,hscale.positive]
    rw [← inner_conj_symm,hreach hv hu hh,map_zero]
  · have hb := Shot.ring_cost hscale.large hscale.budget hscale.unit hscale.cost hscale.gate
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hb
      (by norm_num : (0:ℝ) ≤ 16)).trans ?_) (by positivity)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by
      linarith only [pow_le_pow_right₀ hscale.large (by decide : 5 ≤ 11),
        pow_nonneg hn 5]) (Real.sqrt_nonneg _)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem terminal_local (hi : i < s.grid.k) (ht : t ∈ s.grid.arc i)
    (hscale : h.RingScale hi.le ht γ L)
    (hR : 163850*(w₀) ≤ R)
    (hnear : dist p.1 p.2 ≤ 32769*(w₀)) {z z' : ℕ → Ω}
    (hV : ∀ u : H₀, Inside u p.1 (R/5) → s.potentialAt i w z u = s.potentialAt i w z' u)
    (hT : ∀ u : H₀, Inside u p.1 (R/5) →
      h.correctedJet U a i v z u = h.correctedJet U a i v z' u) :
    ‖h.terminalLive hi.le ht v U a p z - h.terminalLive hi.le ht v U a p z'‖ ≤
      (B₀)*(‖kinetic v.2.1‖+(‖h.correctedJet U a i v z‖+‖h.correctedJet U a i v z'‖)) := by
  let source := h.contact hi.le ht
  have hr : 32770*(w₀) ≤ R/5 := by linarith only [hR]
  have he {u : H₀} (hu : Inside u p.2 (w₀)) : Inside u p.1 (R/5) := by
    filter_upwards [hu] with x hx
    intro hy
    apply hx
    intro ht'
    apply hy
    rw [dist_comm] at hnear
    exact (dist_triangle x p.2 p.1).trans ((add_le_add
      (show dist x p.2 ≤ (w₀) from ht') hnear).trans (by linarith only [hr]))
  unfold terminalLive
  rw [neg_sub_neg,norm_sub_rev]
  refine Shot.relative_slots v.2.1 (h.correctedJet U a i v z') (h.correctedJet U a i v z)
    hscale.positive hscale.short hscale.large hscale.budget hscale.unit
    hscale.cost hscale.gate (hscale.side z' p.1) (hscale.side z' p.2)
    (hscale.side z p.1) (hscale.side z p.2) (hscale.potential z') (hscale.potential z)
    (hscale.green z) hscale.inverse ?_ ?_ (fun h => False.elim ((not_lt.mpr hnear) h))
  · intro _ u hu
    apply (show s.potentialAt i w z (u:H₀) = s.potentialAt i w z' (u:H₀) →
        source.b.V z (u:H₀) = source.b.V z' (u:H₀) by
      rw [h.potential,h.potential];exact fun h => h)
    apply hV
    exact hu.elim (fun h => h.mono (by linarith only [hr,hscale.positive])) he
  · intro u v _ hv
    rw [hT _ (he hv)]


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
