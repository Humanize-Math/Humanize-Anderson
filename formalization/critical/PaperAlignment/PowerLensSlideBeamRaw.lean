import PaperAlignment.PowerLensSlideBeamLocal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slideBeamRawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3900000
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




open Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance slideBeamRawSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slideBeamRawBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


open Metric
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)

set_option Elab.async false
open Shot Even
variable {dP : ℝ}

open Room
variable [HeatRatio] {σ : ℝ} (hσ : 0 < σ)

def beamRead (a : Contact (ℕ → Ω) β) (p : PT) (U : Op) :=
  a.inversePoint ((a.S:ℂ) • U) p

theorem beam_read_norm (a : Contact (ℕ → Ω) β) (ha : a.S ≤ 1) (p : PT) (U : Op) :
    ‖beamRead a p U‖ ≤ ratioConst^2 * ‖U‖ := by
  let f (x : UnitTorus) := ((a.S^2:ℝ):ℂ) • ratioSource a x
  have he : beamRead a p U = ⟪f p.1,U (f p.2)⟫_ℂ := by
    unfold beamRead Contact.inversePoint f
    rw [ContinuousLinearMap.smul_apply,inner_smul_right,map_smul,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal]
    push_cast
    ring
  have hf (x : UnitTorus) : ‖f x‖ ≤ ratioConst := ratio_particle_bound a ha x
  rw [he]
  refine (norm_inner_le_norm _ _).trans ?_
  exact (mul_le_mul (hf p.1) ((U.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hf p.2)
    (norm_nonneg _))) (norm_nonneg _) ratio_const_nonneg).trans_eq (by ring)

theorem beam_read_order (a : Contact (ℕ → Ω) β) (ha : a.S ≤ 1) (x : PT)
    {p : ℝ} {U : (ℕ → Ω) → Op} (hu : BoundUpTo ν₀ p U H) :
    BoundUpTo ν₀ p (fun z => beamRead a x (U z)) (ratioConst^2*H) := by
  have hc : Continuous (beamRead a x) := by unfold beamRead Contact.inversePoint; fun_prop
  refine ⟨mul_nonneg (sq_nonneg _) hu.1,fun r hr => ?_⟩
  obtain ⟨hm,hb⟩ := hu.2 r hr
  have he : eLpNorm (fun z => beamRead a x (U z)) (ENNReal.ofReal r) ν₀ ≤ ENNReal.ofReal (ratioConst^2*H) := by
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
    have hi := eLpNorm_const_smul (ratioConst^2) U (ENNReal.ofReal r) ν₀
    rw [← ofReal_norm_eq_enorm,Real.norm_of_nonneg (sq_nonneg _)] at hi
    refine (eLpNorm_mono ?_).trans (hi.le.trans (mul_le_mul_of_nonneg_left hb bot_le))
    intro z
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    exact beam_read_norm a ha x (U z)
  exact ⟨⟨hc.comp_aestronglyMeasurable hm.1,he.trans_lt ENNReal.ofReal_lt_top⟩,he⟩

def physicalRow (hk : k ≤ endIndex) (X : TangentV) (hj : j ≤ s.grid.k)
    {t : ℝ} (ht : t ∈ s.grid.arc j) (p : PT) (z : ℕ → Ω) :=
  beamRead ((h₀).contact hj ht) p (d.rawDerivative hk X hj ht z)

theorem physical_row_order {p : ℝ} (hh : d.ShortPointOrders hσ X p H)
    (hk : k ≤ endIndex) (hj : j ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc j) (x : PT) :
    BoundUpTo ν₀ (2*p) (d.physicalRow hk X hj ht x) (ratioConst^2*H) :=
  beam_read_order _ ((h₀).observation_time hj ht) x (hh hk hj ht).1

theorem beam_input_row (hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) (x : PT) :
    let e := s.scheduled d.fit d.small hj
    d.beamInput hj hk X x = d.physicalRow hk X e.bound e.arc x := by
  intro e
  funext z
  let a := d.site hj
  rw [d.beam_input_eq hj hk X x z]
  unfold physicalRow beamRead rawDerivative
  dsimp only
  rw [smul_smul,←Complex.ofReal_mul,mul_neg,mul_inv_cancel₀ (show ((h₀).contact e.bound e.arc).S ≠ 0 from a.positive.ne'),
    Complex.ofReal_neg,Complex.ofReal_one,neg_smul,one_smul]
  rfl

theorem beam_input_order {p : ℝ} (hh : d.ShortPointOrders hσ X p H)
    (hj : j ≤ endIndex) (hk : k ≤ endIndex) (x : PT) :
    BoundUpTo ν₀ (2*p) (d.beamInput hj hk X x) (ratioConst^2*H) := by
  rw [d.beam_input_row hj hk X x]
  exact d.physical_row_order hσ hh hk _ _ x

end Board
end Gauge
end Critical.Shield.Method.Vary
end
