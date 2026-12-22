import PaperAlignment.PowerLensSwitchClaim
import PaperAlignment.PowerLensSlideLaw
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulSlideData : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
set_option Elab.async false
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
open Shot
variable {x : UnitTorus} {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100) (X : TangentV)
local notation "fz" => s.grid.logPoint (j+1)
local notation "ft" => s.grid.t (j+1)
local notation "fr" => Real.sqrt (ft)


variable [HeatRatio]
open Alarm.OffBall.Source
variable {K₀ H τ c : ℝ} {a v : ℕ}


structure SlidingInputs (d : Board s w N θ M) (X : TangentV) (k a v o : ℕ) (H K₀ τ : ℝ) : Prop where
  regular : Regime 0 N θ
  large : 800 ≤ N
  small : β ≤ 1/100000000
  price : 2 ≤ K₀
  initial : 0 ≤ H
  floor : Real.exp (-A)*H ≤ d.paperMajor X H k
  major : d.paperMajor X H k ≤ d.mildFullMajor hσ X H k
  scale : H ≤ Real.exp A*d.mildFullMajor hσ X H k
  tau : 0 < τ
  separation : 480*((a:ℝ)+1)/τ ≤ A
  green : greenRate (v+1) A ≤ 1
  inverse : Real.exp (-2*A) ≤ (A^(v+1))⁻¹
  far : briefQuietRate hσ uσ q A (historyExponent m+52) * A^6 ≤ Real.exp (-2*A)
  guard : ∀ l ≤ s.grid.firstFace (-β*A),
    (ν₀).real (d.room.self_of_nhds.safe l)ᶜ ≤ Real.exp (-(256*(historyExponent m+65))*A)
  account : s.Account (Real.exp (2*A))
  higher : d.Higher X 256 (A^6*H) (historyExponent m+52)
  crude : d.ShortPointOrders hσ X 128 (Real.exp ((historyExponent m+62)*A)*H)
  estimates : ∀ t : ℝ, rad k ≤ Real.exp t → Real.exp t ≤ rad (k+1) → ∀ e : s.Shot t,
    d.MildPaper hσ e X k a H K₀ τ ∧ d.MildRare hσ e X k (a+1) H ∧
    d.SlidingCurrentSuppressed hσ X H k e 1 (v+1) (max o 12)

end Board
end Gauge
end Critical.Shield.Method.Vary
end
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory Filter Set Critical.Tangent.Even
open scoped ENNReal
set_option Elab.async false
set_option maxHeartbeats 1300000

variable {α G : Type} [MeasurableSpace α] [NormedAddCommGroup G]
  {μ : Measure α} {A H : ℝ} {S : Set α} {V : α → G}


variable [IsProbabilityMeasure μ]


theorem sliding_exclusion {F U : Set α} {c Q : ℝ} {v : ℕ}
    (hA : 0 < A) (hv : Real.exp (-2*A) ≤ (A^v)⁻¹)
    (hh : 0 ≤ H) (hQ : 0 ≤ Q) (hhQ : H ≤ Real.exp A*Q)
    (hF : MeasurableSet F) (hU : MeasurableSet U)
    (hB : Bound μ 256 V (Real.exp ((c+62)*A)*H))
    (h : μ.real Fᶜ ≤ Real.exp (-(256*(c+65))*A))
    (hg : Bound μ 128 (U.indicator V) (1*((A^v)⁻¹*Q))) :
    Bound μ 128 ((U ∪ Fᶜ).indicator V) ((1+1)*((A^v)⁻¹*Q)) := by
  refine immediate_remove hA hv hh hQ hhQ hF MeasurableSet.univ (hU.union hF.compl) hB
    (by simpa using h) ?_
  rw [Measure.restrict_univ]
  have hi : Bound (μ.restrict U) 128 V (1*((A^v)⁻¹*Q)) :=
    ⟨hg.pos,hB.measured.restrict,by rw [←eLpNorm_indicator_eq_eLpNorm_restrict hU];exact hg.upper⟩
  refine hi.mono_measure (Measure.restrict_mono ?_ le_rfl)
  intro x hx
  exact hx.2.elim id fun hz => (hz hx.1).elim

end Critical.Shield.Method.Vary.Gauge.Board
end
