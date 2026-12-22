import PaperAlignment.PowerLensMildMotion
import PaperAlignment.PowerLensUniformLinear
import PaperAlignment.EarlierBriefSlot
/-! Raw noise localization of a tangent entry at a short positive heat ratio. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance briefExactFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 940000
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

local instance briefExactSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance briefExactBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)





open Shot
local notation "PT" => UnitTorus × UnitTorus

set_option Elab.async false
variable {τ : ℝ} (hτ : 0 < τ) {p : ℕ} {t : ℝ}
omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem brief_same_row {Z : Type} [MeasurableSpace Z] {a : Contact Z β}
    {z y : Z} (v : State) (T : Op) (h : a.b.V z = a.b.V y) :
    sandwich a z v T = sandwich a y v T := by
  have he (f : H₀) : lift a z f = lift a y f := by
    have hu : a.T z (lift a y f) = f := by
      have hh : a.T y (lift a y f) = f := (a.inverse y).apply_inverse _
      rw [Contact.T,RealAxis.HeatSymbol.screened_apply,Sample.apply,h] 
      rw [Contact.T,RealAxis.HeatSymbol.screened_apply,Sample.apply] at hh
      exact hh
    have hv := (a.inverse z).inverse_apply (lift a y f)
    rw [hu] at hv
    exact Subtype.ext hv
  have hg : a.G z = a.G y :=
    ContinuousLinearMap.ext fun f => congrArg Subtype.val (he f)
  have hi : insertion a z v = insertion a y v :=
    ContinuousLinearMap.ext fun f => congrArg (kineticJet v) (he f)
  rw [Shot.sandwich,Shot.sandwich,hg,hi]

theorem brief_exact_local (h : Regime C N θ) (hk : k ≤ endIndex) (X : TangentV)
    (hw : w ∈ Plate β J A) (hl : l < s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l)
    {S : ℝ} (hs : (Real.exp t)^2 ≤ S) (ht' : rad k ≤ Real.sqrt S)
    (hr : Cubic.Warm.zone N (nearThreshold m φ M) θ S ≤ R)
    (hL : (20*m.dependency)*A*Real.exp t ≤ R) (x : PT)
    (hR : 5 ≤ R) :
    ∃ Y : (ℕ → Ω) → ℂ, Measurable[(OffBall.rawInfo W (testing R x.1)).space] Y ∧
      ∀ p : ℕ, Bound ((ν₀).restrict ((h₀).safe l)) p
        (fun z => d.shortRowEntry hτ hk X hl.le ht x z - Y z) 0 := by
  have hf (u : H₀) : Inside u x.1 (R/5) :=
    .of_forall fun y hy => (hy (Metric.mem_closedBall.mpr
      ((torus_pair_dist (y,x.1)).trans (by linarith only [hR])))).elim
  let hm := (OffBall.rawInfo W (testing R x.1)).le
  have hx : AEStronglyMeasurable (d.shortRowEntry hτ hk X hl.le ht x) ((ν₀).restrict ((h₀).safe l)) :=
    (d.shortRow_measured hτ hk X hl.le ht x).mono_measure Measure.restrict_le_self
  have hpair : ∀ᵐ z ∂Twin.law ν₀ hm, z.1 ∈ (h₀).safe l → z.2 ∈ (h₀).safe l →
      ‖d.shortRowEntry hτ hk X hl.le ht x z.1 - d.shortRowEntry hτ hk X hl.le ht x z.2‖ ≤ (0:ℝ) + 0 := by
    filter_upwards [d.mirror h h.power hk X hw hl ht hs ht' hr hL x.1] with z hz hz₁ hz₂
    let a := (h₀).contact hl.le ht
    let v := (forward (r₀) w.2.1.2.1 X).2.1
    have hh : a.b.V z.1 = a.b.V z.2 := by
      have hu : s.potentialAt l w z.1 = s.potentialAt l w z.2 :=
        ContinuousLinearMap.ext fun u => hz.1 u (hf u)
      rw [(h₀).potential,(h₀).potential] at hu
      exact hu
    have hu : d.driver hk X l z.1 = d.driver hk X l z.2 :=
      ContinuousLinearMap.ext fun u => hz.2 hz₁ hz₂ u (hf u)
    change ‖Reading.shortReport a.positive hτ (sandwich a z.1 v (d.driver hk X l z.1)) x -
      Reading.shortReport a.positive hτ (sandwich a z.2 v (d.driver hk X l z.2)) x‖ ≤ _
    rw [hu,brief_same_row v _ hh,sub_self,norm_zero,zero_add]
  obtain ⟨Y,hY,hy⟩ := Twin.complex_interval (E:=fun _ => 0) ((h₀).safe_meas hl.le)
    hx aestronglyMeasurable_const hpair
  refine ⟨Y,hY,?_⟩
  intro p
  have hmy := (hY.mono hm le_rfl).aestronglyMeasurable (μ:=(ν₀).restrict ((h₀).safe l))
  have hb : Bound ν₀ p (fun _ => (0:ℝ)) 0 := Bound.constant (by simp)
  refine (hb.mono_measure Measure.restrict_le_self).major (hx.sub hmy) ?_
  filter_upwards [(ae_restrict_iff' ((h₀).safe_meas hl.le)).mpr hy] with z h'
  simpa only [mul_zero,norm_zero] using h'




end Board
end Gauge
end Critical.Shield.Method.Vary
end