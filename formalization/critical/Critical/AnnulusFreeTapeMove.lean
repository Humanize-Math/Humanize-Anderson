import Critical.AnnulusFreeProbeMove
import Critical.AnnulusFreeRead
import Critical.AnnulusFreePrimitiveShift

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularCycleTapeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annularCycleTapeSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularCycleTapeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem aligned_tube (hj : j < endIndex)
    {t u : UnitTorus} {i k : C₁} (hx : tile u k = tile t i + x) :
    let S := (d.pairs (k:=j+1) hj).stencil (endLevel)
    Align (S.region (d.rowTag hj i) t) (S.region (d.rowTag hj k) u)
      (shiftBundle (endLevel+1) x) := by
  let T := d.pairs (k:=j+1) hj
  let p := d.rowTag hj i
  have hw := T.width p
  intro _ a
  have hv := shift_tube (n:=endLevel) (T.level p) (tile t i) x hw a
  rw [← hx] at hv
  exact hv

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem shifted_basis (hj : j < endIndex) {t u : UnitTorus} {i k : C₁}
    (hx : tile u k = tile t i + x) :
    shiftBundle (endLevel+1) x (d.rowBasis hj t i) = d.rowBasis hj u k := by
  letI := d.slice_pos hj
  have ho : (0:ℝ) < ord := by exact_mod_cast NeZero.pos (ord)
  change shiftBundle _ x (Cylindrical.Local.test (endLevel) (tile t i) (ord:ℝ)⁻¹) =
    Cylindrical.Local.test (endLevel) (tile u k) (ord:ℝ)⁻¹
  rw [hx]
  exact translated_basis _ _ _ (inv_pos.mpr ho) (inv_le_one_of_one_le₀ (by
    exact_mod_cast NeZero.pos (ord)))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem shifted_noise (hj : j < endIndex) {t u : UnitTorus} {i k : C₁}
    (hx : tile u k = tile t i + x) :
    ∀ᵐ z ∂π.law, d.rowNoise hj t i z.1 = d.rowNoise hj u k z.2 := by
  have hh := π.shifted_sample (d.rowBasis hj t i)
  rw [d.shifted_basis hj hx] at hh
  exact hh

variable {d π}

theorem Travels.shift_values (hm : MovingProbes m) (hc : (h₀).FrozenMatch)
    (hs : d.ShiftClosed π) {hj : j < endIndex} (h : d.Travels π hj.le X)
    {t u : UnitTorus} {i k : C₁} (hx : tile u k = tile t i + x) :
    ∀ᵐ z ∂π.law, d.rowValue hj X t i z.1 = d.rowValue hj X u k z.2 := by
  let b := d.walk X (j+1) j
  have hi (y : UnitTorus) : Integrable (b.read y) (ν₀) := by
    have hh : Measurable (b.read y) := b.measured.comp (measurable_const.prodMk measurable_id)
    exact (integrable_const (μ:=ν₀) (Real.exp (10*A))).mono' hh.aestronglyMeasurable
      (.of_forall fun z => by rw [Real.norm_eq_abs]; exact b.bound _ _)
  have he : b.read (tile t i) ∘ Prod.fst =ᵐ[π.law] b.read (tile u k) ∘ Prod.snd := by
    filter_upwards [h.shift_scan (hj:=hj) hm hc hs] with z hz
    rw [Function.comp_apply,Function.comp_apply,hx]
    exact (hz _).symm
  have hn : (∫ z, b.read (tile t i) z ∂ν₀) = ∫ z, b.read (tile u k) z ∂ν₀ := by
    have ha {a : (ℕ → Ω) × (ℕ → Ω) → ℕ → Ω} (ha : MeasurePreserving a π.law (ν₀))
        (y : UnitTorus) : (∫ z, b.read y (a z) ∂π.law) = ∫ z, b.read y z ∂ν₀ := by
      rw [← integral_map ha.measurable.aemeasurable (show AEStronglyMeasurable (b.read y)
        (π.law.map a) by rw [ha.map_eq];exact (hi y).aestronglyMeasurable),ha.map_eq]
    rw [← ha π.left,← ha π.right]
    exact integral_congr_ae he
  have h₁ := π.tape_cond ((h₀).channels (endLevel)) (d.aligned_tube hj hx)
    (hi (tile t i)) (hi (tile u k)) he
  filter_upwards [h₁, π.left.quasiMeasurePreserving.ae (d.row_conditional hj X t i),
    π.right.quasiMeasurePreserving.ae (d.row_conditional hj X u k)] with z hz hl hr
  exact hl.trans ((congrArg₂ (·-·) hz hn).trans hr.symm)

end Board
end Gauge
end Critical.Shield.Method.Vary
