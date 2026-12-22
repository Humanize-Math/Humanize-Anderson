import Critical.AnnulusFreeCollect
import Critical.AnnulusFreeScaleLaw
import Critical.TangentSlotNearAmount
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFreeReadBillFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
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

local instance annulusFreeReadBillSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFreeReadBillBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open Metric

open Even FreeSum

local notation "ℓ₀" => M*Real.log N





private theorem lifted_saved_delta {α : Type} [MeasurableSpace α] {μ : Measure α}
    {ν : Measure (α × α)} {S : Set α} (hs : MeasurableSet S)
    (h₁ : MeasurePreserving Prod.fst ν μ) (h₂ : MeasurePreserving Prod.snd ν μ)
    {Y : α → Op} (hy : AEStronglyMeasurable Y (μ.restrict S)) :
    AEStronglyMeasurable (fun z => Y z.1 - Y z.2) (ν.restrict (S ×ˢ S)) := by
  refine ⟨fun z => hy.mk Y z.1-hy.mk Y z.2,
    ((hy.stronglyMeasurable_mk.comp_measurable measurable_fst).sub
      (hy.stronglyMeasurable_mk.comp_measurable measurable_snd)),?_⟩
  have he := (ae_restrict_iff' hs).mp hy.ae_eq_mk
  apply (ae_restrict_iff' (hs.prod hs)).mpr
  filter_upwards [h₁.quasiMeasurePreserving.ae he,h₂.quasiMeasurePreserving.ae he] with z hz hz' hu
  exact congrArg₂ (·-·) (hz hu.1) (hz' hu.2)


private theorem cube_from_cells {α : Type} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {b r ℓ : ℝ} (hb : 0 ≤ b) (hr : 0 < r)
    (x : UnitTorus) (F : PT → α → ℝ) (hF : Measurable (Function.uncurry F))
    (hu : ∀ v ∈ Shot.cube r ℓ x, Bill ν (F v) b) :
    Capped ν 128 (fun z => (r^8)⁻¹ * ∫ v in Shot.cube r ℓ x, F v z)
      ((2*(|ℓ|+1))^4*b) := by
  let U := Shot.cube r ℓ x
  have hU : MeasurableSet U :=
    (measurableSet_lt (measurable_fst.dist (measurable_const (a:=x))) measurable_const).inter
      (measurableSet_le (measurable_fst.dist measurable_snd) measurable_const)
  have ha := average_scaled (ν:=(volume : Measure PT)) (Y:=F)
    (B:=(volume : Measure PT).real U*b) hU hF
    (mul_nonneg measureReal_nonneg hb)
    (fun v hv => by simpa only [abs_of_nonneg measureReal_nonneg] using
      (hu v hv).scale ((volume : Measure PT).real U))
  have hg := (ha.scale (r^8)⁻¹).mono (b:=(2*(|ℓ|+1))^4*b) (by
    rw [abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Shot.cube_volume hr (ℓ) (x)) hb) (by positivity : 0 ≤ (r^8)⁻¹)).trans_eq ?_
    rw [←mul_assoc,←mul_assoc,inv_mul_cancel₀ (by positivity),one_mul])
  apply Bound.capped
  exact ⟨hg.nn,hg.meas.aestronglyMeasurable,by simpa only [Nat.cast_ofNat] using hg.bound⟩

/-- A bound for the actual kernel at every pair in a cell yields a bound
for the saved scalar observable on the same pair of tapes. -/
theorem saved_average (hj : j < endIndex) (X : TangentV) (t : UnitTorus) (i : C₁)
    {b : ℝ} (hb : 0 ≤ b) (hm : 1 ≤ ℓ₀)
    (hs : let S := (h₀).safe (level s N θ j)
          let ν := (Twin.law (ν₀) (d.localRead_le hj t i)).restrict (S ×ˢ S)
          ∀ p : PT, dist p.1 (tile t i) ≤ 3/2*((ℓ₀)*rad j) →
            dist p.2 (tile t i) ≤ 3/2*((ℓ₀)*rad j) →
            Capped ν 128 (fun z =>
              Reading.report (d.site hj.le).positive (d.current hj.le hj.le X z.1) p -
                Reading.report (d.site hj.le).positive (d.current hj.le hj.le X z.2) p) b) :
    d.SavedPair hj X t i ((2*(|ℓ₀|+1))^4*b) := by
  let S := (h₀).safe (level s N θ j)
  let ν := (Twin.law (ν₀) (d.localRead_le hj t i)).restrict (S ×ˢ S)
  let Y := d.current hj.le hj.le X
  let U := Shot.cube (rad j) (ℓ₀) (tile t i)
  let σ := s.scheduled d.fit d.small hj.le
  let Z := fun z : (ℕ → Ω) × (ℕ → Ω) => Y z.1-Y z.2
  have hZ : AEStronglyMeasurable Z ν := lifted_saved_delta
    ((h₀).safe_meas σ.bound) (Twin.first _ _) (Twin.second _ _) (d.live_measurable hj.le hj.le X)
  let T := hZ.mk Z
  let F (v : PT) z := (σ.cubeEntry (h₀) (T z) v).re
  have hme (v : PT) : Measurable (F v) := by
    have hc : Continuous (fun V => (σ.cubeEntry (h₀) V v).re) := by
      unfold Shot.cubeEntry physicalHeatSmoothedKernel; fun_prop
    exact (hc.comp_stronglyMeasurable hZ.stronglyMeasurable_mk).measurable
  have hF : Measurable (Function.uncurry F) := by
    refine measurable_uncurry_of_continuous_of_measurable ?_ ?_
    · intro z
      exact Complex.continuous_re.comp (continuous_const.mul
        (continuous_physicalHeatSmoothedKernel (Shot.warm_pos (d.site hj.le).positive) (T z)))
    · exact hme
  have hr := d.fit.pos hj.le
  have hu : ∀ v ∈ U, Bill ν (F v) b := by
    intro v hv
    have hc : rad j ≤ (ℓ₀)*rad j := le_mul_of_one_le_left hr.le hm
    have hv₁ : dist v.1 (tile t i) < rad j / 2 := hv.1
    have hv₂ : dist v.2 (tile t i) ≤ (ℓ₀)*rad j + rad j/2 := by
      refine (dist_triangle v.2 v.1 _).trans (add_le_add ?_ hv₁.le)
      rw [dist_comm]; exact hv.2
    have he : Capped ν 128 (F v) b := by
      refine (hs v (by linarith only [hr,hv₁,hc]) (by linarith only [hr,hv₂,hc])).major ?_
      filter_upwards [hZ.ae_eq_mk] with z hz
      have hx : σ.cubeEntry (h₀) (T z) v =
          Reading.report (d.site hj.le).positive (Y z.1) v -
            Reading.report (d.site hj.le).positive (Y z.2) v := by
        change σ.cubeEntry (h₀) (hZ.mk Z z) v = _
        rw [← hz]
        change σ.cubeEntry (h₀) (Y z.1-Y z.2) v = σ.cubeEntry (h₀) (Y z.1) v -
          σ.cubeEntry (h₀) (Y z.2) v
        simp only [Shot.cubeEntry,physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,
          inner_sub_right,mul_sub]
      unfold F
      rw [hx,Real.norm_eq_abs]
      exact Complex.abs_re_le_norm _
    have hf := hme v
    have hc' := (he.bound hf.aestronglyMeasurable).upper
    simp only [Nat.cast_ofNat] at hc'
    exact ⟨hb,hf,hc'⟩
  have hx := cube_from_cells hb hr (ℓ:=ℓ₀) (tile t i) F hF hu
  refine hx.major ?_
  filter_upwards [hZ.ae_eq_mk] with z hz
  change ‖d.cellProbe hj t i (Z z)‖ ≤ ‖d.cellProbe hj t i (hZ.mk Z z)‖
  rw [hz]

end Board
end Gauge
end Critical.Shield.Method.Vary
