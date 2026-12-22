import Critical.AnnulusFreeMaterialGate
import Critical.AnnulusFreeCollar

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularCycleRateBillFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




open Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance annularCycleRateBillSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularCycleRateBillBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


theorem projected_mem (hj : j < endIndex) (X : TangentV) (t : UnitTorus) (i : C₁) :
    Integrable (fun z => Shot.factor A (r₀) w.2.1.2.1 X • d.rowGradient hj X t i z) (ν₀) := by
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  have hc : 0 < c := Shot.factor_pos A (r₀) w.2.1.2.1 X
  let b := d.walk X (j+1) j
  have he : Even.Bound ν₀ 128 (b.read (tile t i)) (Real.exp (10*A)*c/c) := by
    rw [mul_div_cancel_right₀ _ hc.ne']
    have hv : Measurable (b.read (tile t i)) :=
      b.measured.comp (measurable_const.prodMk measurable_id)
    refine ⟨(Real.exp_pos _).le,hv.aestronglyMeasurable,?_⟩
    refine (eLpNorm_mono (g:=fun _ => Real.exp (10*A)) ?_).trans ?_
    · intro z
      rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact b.bound _ _
    rw [eLpNorm_const' _ (by norm_num) (by norm_num)]
    simp [Real.enorm_eq_ofReal_abs]
  have hb := d.row_primitive hj X t i (d.row_extreme hj X t i (π:=Real.exp (10*A)*c) he)
  have hy : MemLp (fun z => ‖c • d.rowGradient hj X t i z‖) 128 (ν₀) :=
    ⟨hb.meas.aestronglyMeasurable,hb.bound.trans_lt ENNReal.ofReal_lt_top⟩
  exact (integrable_norm_iff ((d.primitive_strong hj X t i).const_smul c).aestronglyMeasurable).mp
    (hy.integrable (by norm_num))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem screen_test (hj : j < endIndex) (t : UnitTorus) {H₁ : Set (ℕ → Ω)}
    (hm : MeasurableSet H₁) (R : ℝ) {c : ℝ} (hc : 0 ≤ c) (i : C₁)
    {Y : (ℕ → Ω) → D₀} (hy : StronglyMeasurable Y) (hi : Integrable Y (ν₀)) :
    Integrable (fun z => d.cellScreen hj t H₁ R c i z (Y z)) (ν₀) := by
  refine Integrable.mono' (hi.norm.const_mul c)
    (beam_link (d.screen_meas hj t hm R c i) hy).aestronglyMeasurable (.of_forall fun z => ?_)
  exact ((d.cellScreen hj t H₁ R c i z).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (aperture_bound hc z) (norm_nonneg _))


end Board
end Gauge
end Critical.Shield.Method.Vary
