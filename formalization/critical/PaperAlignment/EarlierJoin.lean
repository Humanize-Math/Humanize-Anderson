import PaperAlignment.EarlierSelection
import PaperAlignment.EarlierMiddle
import PaperAlignment.EarlierLabels

/-! Simultaneous physical estimates, including the actual intermediate charges on the same good set. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ}
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0

local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces



variable {Z K₂ y : ℝ}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "idx" => Fin (2*(2*n)+1)
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "which" => candidate θ (chosenPower Z) k
local notation "PT" => UnitTorus × UnitTorus



local notation "depth" => historyDepth θ (chosenPower Z) (2*n)

def PhysicalPoint (D : Set (ℕ → Ω)) {d : Board s w N θ M} {hk : k < endIndex}
    {e : s.Shot y} {X : TangentV} {Z : ℝ} {n : ℕ} {g : LegRule q} {K₂ : ℝ} (t : PointTable (Ω := Ω) (s := s) d hk e X Z n g K₂) : Prop :=
    ∀ᵐ z ∂ν₀, ∀ᵐ z' ∂ν₀, z ∈ d.good → z' ∈ d.good →
    z ∉ D → z' ∉ D →
    z ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
    z' ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
    ∀ p : PT, ∃ a : Fin (2*(2*n)+1),
      let i := candidate θ (chosenPower Z) k a
      let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) a.val).trans hk.le
      let r := A^2*Real.exp y
      let C' := pulsePrice (d.point e).S (d.site hi).S g.L A g.κ
      Real.exp y/(n₀)^(largePower θ (chosenPower Z) (2*n)) ≤ rad i ∧ rad i ≤ Real.exp y/(n₀)^Z ∧
      ∀ v, v = z ∨ v = z' →
        (∀ x, d.ChangeCells i hi X y n x v) ∧
        (∀ u ∈ ({p.1,p.2} : Set UnitTorus),
          d.room.self_of_nhds.Vacant v u (A^2*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1))) ∧
        Reading.report (d.point e).positive (d.pointRow e hi X v) p =
          d.pointOld e hi X v p - Reading.jump (d.point e) v
            (-(scaling w A (r₀) X) • d.changeSum y hi X v) p ∧
        ∀ x : UnitTorus, dist p.1 x ≤ r → dist p.2 x ≤ r →
          ‖d.pointOld e hi X v p‖ ≤ scaling w A (r₀) X *
            (C' * (t.panel a).sum x r g.κ v + t.error v)

theorem physical_point {D : Set (ℕ → Ω)} {d : Board s w N θ M} {hk : k < endIndex}
    {e : s.Shot y} {X : TangentV} {Z : ℝ} {n : ℕ} {g : LegRule q} {K₂ : ℝ} (t : PointTable (Ω := Ω) (s := s) d hk e X Z n g K₂)
    (hr : Regime C N θ)
    (hl : rad k ≤ Real.exp y) (hu : Real.exp y ≤ rad (k+1))
    (hD : ∀ z ∉ D, Cloud.RecentCells s.grid (fun r => d.room.self_of_nhds.mask r z)
      s.grid.k n (historyDepth θ (chosenPower Z) (2*n)))
    (ht : PointCertified t) (hf : d.ChangesAt e hk X) :
    PhysicalPoint D t := by
  have hc (z) (hz : z ∉ D) : Cloud.RecentCells s.grid (fun r => d.room.self_of_nhds.mask r z)
      (ind (k+1)) n (historyDepth θ (chosenPower Z) (2*n)) :=
    fun j hj hj' => hD z hz j (hj.trans (d.restart_level_open hk).le) hj'
  have hA := d.fit.positive.le.trans d.fit.low
  unfold PhysicalPoint
  unfold PointCertified at ht
  unfold ChangesAt at hf
  filter_upwards [ht,hf] with z h h₁
  filter_upwards [h,hf] with z' h₀ h₂ hz hz' hd hd' hs hs' p
  obtain ⟨a,ha,hb,hv⟩ := h₀ hz hz' ((hc z hd).compact hA) ((hc z' hd').compact hA) p
  refine ⟨a,ha,hb,?_⟩
  intro v hw
  obtain ⟨_,hg,hp,he⟩ := hv v hw
  let i := candidate θ (chosenPower Z) k a
  have hi : i ≤ k := candidate_le _
  refine ⟨?_,hg,?_,he⟩
  · rcases hw with rfl|rfl
    · exact d.point_cells hr hk hl hu (hc _ hd) a X
    · exact d.point_cells hr hk hl hu (hc _ hd') a X
  rw [hp]
  rcases hw with rfl|rfl
  · rw [h₁ hz hs i hi p]
  · rw [h₂ hz' hs' i hi p]

end Board
end Gauge
end Critical.Shield.Method.Vary