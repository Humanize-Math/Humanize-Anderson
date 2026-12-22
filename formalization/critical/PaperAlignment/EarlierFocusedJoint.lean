import PaperAlignment.EarlierFocusedHistory
import PaperAlignment.EarlierFocusedActive
import PaperAlignment.EarlierFocusedLevels

/-! A common empty band and at most twice the single-sample number of
actual probe levels for the two trajectories. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedJointInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2600000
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
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)

variable {x b : UnitTorus} {z z' : ℕ → Ω} {J₀ U κ γ δ : ℝ} {X : TangentV}

def EarlierActiveList (hi : i ≤ endIndex) (X : TangentV) (x : UnitTorus)
    (y : ℝ) (z z' : ℕ → Ω) (n : ℕ) (U L κ γ δ : ℝ) :=
  let I := Finset.Ico (ind i) (s.grid.firstFace y)
  let Q := d.inserted hi X z
  let V := d.inserted hi X z'
  ∃ H : Finset ℕ, H.card ≤ 2*n ∧ H ⊆ I ∧
    (∀ j ∈ H, d.EarlierLit x y z z' j ∧
      ∀ a : UnitTorus, dist a x ≤ A^3*Real.exp y → dist a x ≤ U/960 →
        d.EarlierActivePrices hi j a z z' L κ γ δ) ∧
    simultaneousCharges s x y I H Q V ∧
    simultaneousCharges s x y I H (fun _ => 0) Q ∧
    simultaneousCharges s x y I H (fun _ => 0) V

include e in
theorem earlier_focus_joint (hi : i ≤ endIndex)
    (hA : 10 ≤ A) (hu : Real.exp y ≤ rad (k+1)) (hJ : 1 ≤ J₀*(⌊A⌋₊:ℝ)^2)
    (hk : s.grid.firstFace y ≤ ind (k+1))
    (hv : (h₀).Vacant z x (A^4*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1)))
    (hv' : (h₀).Vacant z' x (A^4*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1)))
    (hz : d.ChangeCells i hi X y n x z) (hz' : d.ChangeCells i hi X y n x z')
    (hb : dist b x ≤ U/960)
    (hw : (h₀).EarlierReturnGates (s.grid.firstFace y) b z z' U J₀ L κ γ δ) :
    d.EarlierActiveList hi X x y z z' n U L κ γ δ := by
  obtain ⟨H,hH,hh,hj,h₁,h₂,h₃⟩ := d.earlier_lit_list e hz hz'
  refine ⟨H,hH,hh,?_,h₁,h₂,h₃⟩
  intro j hj'
  refine ⟨hj j hj',?_⟩
  obtain ⟨a,ha,hm⟩ := hj j hj'
  intro u hu' hd
  exact d.earlier_focus_active hi (hh hj') hA hu hJ hk hv hv' ha hm hu'
    (by linarith only [dist_triangle b x u,dist_comm u x,hb,hd]) hw e

end Board
end Gauge
end Critical.Shield.Method.Vary