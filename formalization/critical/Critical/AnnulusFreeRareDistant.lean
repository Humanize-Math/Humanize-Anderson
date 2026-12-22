import Critical.AnnulusFreeRareBackdrop

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusRareDistantFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000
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


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)




open Even Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance annulusRareDistantSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusRareDistantBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


local notation "c₁" => 256*(1+|M|)


local notation "ℓ₀" => M*Real.log N


open Metric
local notation "π₀" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local instance annulusRareDistantVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩


/-- The remaining two bounds for the transfer step concern the unperturbed
and the shifted parts outside the local patch. -/
def OffPatch (hj : j < endIndex) (X : TangentV) (H : ℝ) : Prop :=
  ∀ (hp : GreenSum.Room N θ (GreenSum.roomCost β)),
    letI := d.slice_pos hj
    let v := d.exactView hj hp
    ∀ᵐ t ∂(volume : Measure UnitTorus),
      (∀ i, Bound ν₀ 2 (fun z => d.centeredMeasurement hj X t i z -
        v.raw t (d.rowDirection hj.le X z) i) (N^(-61:ℝ)*H)) ∧
      v.LongRange ((ν₀).restrict ((h₀).safe (level s N θ (j+1))))
        (fun z => d.readRoot hj.le X z + d.rowTest hj.le z (d.stepDirection hj X z t)) M H

theorem outer_rows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hL : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K)
    (hd : DecisionJets W φ m B) (θ : ℝ) :
    ∀ᶠ N in atTop, ∀ {A M J C : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      d.DecisionSignals → w ∈ Plate β J A → ‖w.2.1.2.1‖ ≤ 1 → Regime C N θ →
      d.RowBudget → d.Retention → 100 ≤ Real.log N → cellPrice N M ≤ N → M*Real.log N ≤ N →
      (ν₀).real d.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)) →
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ) {X : TangentV} {H : ℝ},
      d.Higher X 256 H (historyExponent m+52) →
      ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H →
      (forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X ≠ 0 →
        Shot.factor A (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X ≤ Real.exp (8*A)*H) →
      d.OffPatch hj X H → d.OuterTests hj X H := by
  filter_upwards [survey_proximity W φ m B hL hd θ,scheduled_distant W φ m B hL 40,
    background_far W φ m B, eventually_ge_atTop (16384:ℝ),eventually_ge_atTop (200*Real.pi)]
    with N hp hd' hb hn hπ A M J C w s d hs hw hv hg hq hr hℓ hc hl hμ j hj X H hh hf hσ ho
  have ha := hn.trans d.fit.low
  have hv' : (Tangent.Radii.order N A θ j : ℝ) ≤ Real.exp (2*A) :=
    (d.fit.order_high hℓ hj).trans (Real.exp_le_exp.mpr (by linarith only [ha]))
  have h₁ := (d.scheduled_radius hg hj.le).2.2
  have h₁' : A^11*Real.sqrt (s.grid.t (level s N θ j+1)) ≤ 2*A^11*Tangent.Radii.radius N A θ j := by
    refine (mul_le_mul_of_nonneg_left h₁ (by have := s.pos; positivity : 0 ≤ A^11)).trans_eq ?_
    ring
  have h₁'' := hp d hs hw hv hg hj.le X h₁'
  have h₂ : d.WindowDistant hj X :=
    hd' d hs ((by linarith only [ha] : A/2 ≤ A).trans hw.1) hv hg hj.le X
  have h₃ : Alarm.Thermal.Slender (Real.log (Tangent.Radii.radius N A θ j)) := by
    have hu := d.radius_upper hj.le
    refine ⟨Real.exp_le_one_iff.mpr (by linarith),?_⟩
    rw [←neg_neg (Real.log _),Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith only [Real.add_one_le_exp (-(Real.log (Tangent.Radii.radius N A θ j))),hπ,hu,d.fit.low]
  intro hg'
  letI := d.slice_pos hj
  filter_upwards [ho hg'] with t ht
  exact ⟨⟨hb d hj hg' t hg hw h₃ hv',ht.1,
    d.span_far hj hg' t hq hr hh hf hn hc hl hv' hμ h₁'' h₂ hσ⟩,ht.2⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
