import Critical.TangentSlotNearFirst
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearClearFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotNearClearSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearClearBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)




omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem Rest.inside {h : s.Room w} {x : UnitTorus} {z : ℕ → Ω}
    (hv : Rest h i l x R z) (hi : i ≤ k) (hr : L ≤ R) :
    Rest h k l x L z :=
  fun j hj y hy => hv j (Finset.mem_Ico.mpr
    ⟨hi.trans (Finset.mem_Ico.mp hj).1,(Finset.mem_Ico.mp hj).2⟩) y
      (hy.trans (add_le_add hr le_rfl))

/-- The probability statement now refers to a deterministic interval of
faces, independent of the radius of the noise resampling. -/
theorem near_clear (hd : DecisionJets W φ m B) (hd' : d.DecisionSignals)
    (h : Regime C N θ) (hθ : 0 < θ) (hk : k ≤ j) (X : TangentV) (hw : w ∈ Plate β J A)
    (hj : j < endIndex) (hj' : indices j ≤ l) (hl : l < s.grid.k)
    {t F : ℝ} (ht : rtime j ≤ t) (hs : t ∈ s.grid.arc l)
    (hF : nearThreshold m φ M ≤ F) (hr : Cubic.Warm.zone N F θ (radiusTime t) ≤ R)
    (hu : R ≤ A^3*Real.exp t)
    (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (hφ : 2*φ.radius ≤ A) (hm : m.d.φ.radius ≤ A) (ha : m.dependency ≤ A)
    (x : UnitTorus) :
    ∀ᵐ z ∂twins W (testing R x),
      z.1 ∈ (h₀).safe l → z.2 ∈ (h₀).safe l →
      Rest (h₀) (nearFace s N θ j) l x (A^3*Real.exp t) z.1 →
      Rest (h₀) (nearFace s N θ j) l x (A^3*Real.exp t) z.2 →
      ∀ u : UnitTorusDomain, Screen.Supported u (testing (R/5) x) →
        s.potentialAt l w z.1 (u:H₀) = s.potentialAt l w z.2 (u:H₀) ∧
        d.supplied X (hk.trans hj.le) l z.1 (u:H₀) =
          d.supplied X (hk.trans hj.le) l z.2 (u:H₀) := by
  have hw₁ : rad k ≤ Real.sqrt (radiusTime t) := by
    rw [radiusTime,Real.sqrt_sq (Real.exp_pos _).le]
    exact (d.fit.site_le h hk hj.le).trans
      ((Real.log_le_iff_le_exp (d.fit.pos hj.le)).mp ht)
  have hc := (s.grid.onArc hl.le hs).before
  change s.grid.t l ≤ RealAxis.HeatSymbol.time (-t) at hc
  rw [RealAxis.HeatSymbol.time,neg_neg] at hc
  obtain ⟨i,hi,hu',_,hh⟩ := d.near_finish hd hd' h hθ (hk.trans hj.le) X hw hl
    hw₁ hc hF hr hB hφ hm ha x
  have hv := d.nearFace_first hj hj' hl hi hu'
  have hu₁ : R/5 ≤ A^3*Real.exp t := by
    have := s.pos
    linarith only [hu,show 0 ≤ A^3*Real.exp t by positivity]
  filter_upwards [hh] with z hz
  intro h₁ h₂ h₃ h₄
  exact hz h₁ h₂ (h₃.inside hv hu₁) (h₄.inside hv hu₁)
end Board
end Gauge
end Critical.Shield.Method.Vary
