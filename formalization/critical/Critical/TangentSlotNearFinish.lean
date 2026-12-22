import Critical.TangentSlotNearQuiet
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearFinishFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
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

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance slotNearFinishSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearFinishBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)




/-- Local equality of the two potentials, including both parts of the
directional response, at every layer with no insertion near the test. -/
theorem near_finish (hd : DecisionJets W φ m B) (hd' : d.DecisionSignals)
    (h : Regime C N θ) (hθ : 0 < θ) (hk : k ≤ endIndex) (X : TangentV) (hw : w ∈ Plate β J A)
    (hl : l < s.grid.k) {S F : ℝ} (ht : rad k ≤ Real.sqrt S) (hs : s.grid.t l ≤ S)
    (hF : nearThreshold m φ M ≤ F) (hr : Cubic.Warm.zone N F θ S ≤ R)
    (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (hφ : 2*φ.radius ≤ A) (hm : m.d.φ.radius ≤ A) (ha : m.dependency ≤ A)
    (x : UnitTorus) :
    ∃ i ≤ l, s.grid.t l ≤ A^20*s.grid.t i ∧
      ((l:ℝ)-i)*Real.log (1+q.setup.g) ≤ 20*Real.log A ∧
      ∀ᵐ z ∂twins W (testing R x),
        z.1 ∈ (h₀).safe l → z.2 ∈ (h₀).safe l →
        Rest (h₀) i l x (R/5) z.1 → Rest (h₀) i l x (R/5) z.2 →
        ∀ u : UnitTorusDomain, Screen.Supported u (testing (R/5) x) →
          s.potentialAt l w z.1 (u:H₀) = s.potentialAt l w z.2 (u:H₀) ∧
          d.supplied X hk l z.1 (u:H₀) = d.supplied X hk l z.2 (u:H₀) := by
  let v := forward (r₀) w.2.1.2.1 X
  obtain ⟨i,hi,hu,hv,htw⟩ := d.near_start hd h hθ hk X hw hl ht hs hF hr hB hφ hm ha x v
  refine ⟨i,hi,hu,hv,?_⟩
  let hU := (OffBall.rawInfo W (testing R x)).le
  have he := d.near_quiet hd hd' hi hl.le hk X x (R/5)
  have hc : (h₀).safe l ⊆ (h₀).safe i := Shot.later_safe (h₀) hi
  filter_upwards [htw,(Twin.first ν₀ hU).quasiMeasurePreserving.ae he,
    (Twin.second ν₀ hU).quasiMeasurePreserving.ae he] with z hz h₁ h₂
  intro hv₁ hv₂ hr₁ hr₂ u hu
  obtain ⟨he₁,he₂⟩ := h₁ hv₁ hr₁ u hu
  obtain ⟨he₃,he₄⟩ := h₂ hv₂ hr₂ u hu
  obtain ⟨hp,hq⟩ := hz.2 (hc hv₁) (hc hv₂) (u:H₀) hu
  refine ⟨he₁.trans ((hz.1 (u:H₀) hu).trans he₃.symm),he₂.trans (Eq.trans ?_ he₄.symm)⟩
  simp only [supplied,correctedJet,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply,hq]
  rw [hp]

end Board
end Gauge
end Critical.Shield.Method.Vary
