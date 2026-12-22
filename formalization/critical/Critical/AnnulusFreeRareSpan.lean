import Critical.AnnulusFreeRareVersion

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusRareSpanFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annulusRareSpanSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusRareSpanBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


local notation "c₁" => 256*(1+|M|)


local notation "ℓ₀" => M*Real.log N


open Metric
local notation "π₀" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local instance annulusRareSpanVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

private theorem span_delta {α : Type} [MeasurableSpace α] {μ : Measure α}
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



def spanForm (hj : j < endIndex) (hp : GreenSum.Room N θ (GreenSum.roomCost β))
    (t : UnitTorus) (i : C₁) : Op →L[ℝ] ℝ :=
  (rad j)^8 • (d.exactView hj hp).rawForm t i

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem span_apply (hj : j < endIndex) (hp : GreenSum.Room N θ (GreenSum.roomCost β))
    (t : UnitTorus) (i : C₁) (T : Op) :
    d.spanForm hj hp t i T =
      ∫ p in View.stripe (rad j) (tile t i), (Reading.report (d.site hj.le).positive T p).re ∂π₀ := by
  let v := d.exactView hj hp
  have he (p : PT) : (Reading.report (d.site hj.le).positive T p).re =
      (d.site hj.le).S^3 * (v.kernel T p).re := by
    change (((((d.site hj.le).S^3:ℝ):ℂ)) * v.kernel T p).re = _
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  simp_rw [he]
  rw [spanForm,ContinuousLinearMap.smul_apply,smul_eq_mul,View.rawForm_apply,
    View.raw_stripe,one_div,inv_order hj,integral_const_mul,d.site_time]
  rw [← mul_assoc]
  have hr := d.fit.pos hj.le
  congr 1
  field_simp
  ring

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem span_size (hj : j < endIndex) (hp : GreenSum.Room N θ (GreenSum.roomCost β))
    (t : UnitTorus) (i : C₁) (T : Op) :
    ‖d.spanForm hj hp t i T‖ ≤ Shot.readingCost (ℓ₀)*(d.site hj.le).S*‖T‖ := by
  let a := d.site hj.le
  have hu : a.S ≤ 1 := under ((d.radius_upper hj.le).trans (by linarith only [s.pos]))
  have hi := a.positive
  have hc := Reading.report_bound.choose_spec.1
  rw [d.span_apply]
  refine (norm_setIntegral_le_of_norm_le_const
    (C:=Reading.report_bound.choose*a.S*‖T‖) (measure_lt_top _ _) ?_).trans ?_
  · intro p _
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (Reading.report_bound.choose_spec.2 hi hu T p)
  refine (mul_le_of_le_one_right (by positivity) ((measureReal_mono (subset_univ _)).trans_eq measureReal_univ_eq_one)).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hi.le) (norm_nonneg T)
  exact le_mul_of_one_le_right hc (one_le_pow₀ (by linarith only [abs_nonneg (ℓ₀)]))

theorem span_refresh (hj : j < endIndex) (hp : GreenSum.Room N θ (GreenSum.roomCost β))
    (t : UnitTorus) (i : C₁) {b : ℝ} (hb : 0 ≤ b)
    (U₀ : Set UnitTorus)
    (hs : let S := (h₀).safe (level s N θ j)
          let ν := (Twin.law (ν₀) (OffBall.rawInfo W U₀).le).restrict (S ×ˢ S)
          ∀ p : PT, dist p.1 (tile t i) < rad j/2 →
            Capped ν 2 (fun z =>
              Reading.report (d.site hj.le).positive (d.current hj.le hj.le X z.1) p -
                Reading.report (d.site hj.le).positive (d.current hj.le hj.le X z.2) p) b) :
    let S := (h₀).safe (level s N θ j)
    let L := d.spanForm hj hp t i
    Capped ((Twin.law (ν₀) (OffBall.rawInfo W U₀).le).restrict (S ×ˢ S)) 2 (fun z =>
      L (d.rowDirection hj.le X z.1) - L (d.rowDirection hj.le X z.2)) b := by
  intro S L
  let ν := (Twin.law (ν₀) (OffBall.rawInfo W U₀).le).restrict (S ×ˢ S)
  let Y := d.current hj.le hj.le X
  let U := View.stripe (rad j) (tile t i)
  let σ := s.scheduled d.fit d.small hj.le
  let Z := fun z : (ℕ → Ω) × (ℕ → Ω) => Y z.1-Y z.2
  have hZ : AEStronglyMeasurable Z ν := span_delta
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
  have hu : ∀ v ∈ U, Bound ν 2 (F v) b := by
    intro v hv
    have he : Capped ν 2 (F v) b := by
      refine (hs v hv.1).major ?_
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
    exact he.bound (hme v).aestronglyMeasurable

  have hU : MeasurableSet U := measurableSet_ball.prod MeasurableSet.univ
  have hg := second_scaled (ν:=π₀) (Y:=F) (B:=b) hU hF hb (by
    intro v hv
    refine ((hu v hv).scale ((π₀).real U)).mono ?_
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    exact mul_le_of_le_one_left hb ((measureReal_mono (subset_univ _)).trans_eq measureReal_univ_eq_one))
  refine hg.capped.major ?_
  have hS : MeasurableSet S := (h₀).safe_meas σ.bound
  filter_upwards [hZ.ae_eq_mk,ae_restrict_mem (hS.prod hS)] with z hz hm
  rw [d.row_direction_at hj.le X _ hm.1,d.row_direction_at hj.le X _ hm.2,← map_sub,
    sub_sub_sub_cancel_right]
  change ‖L (Z z)‖ ≤ ‖∫ p in U, F p z ∂π₀‖
  rw [hz,d.span_apply]
  exact le_rfl

end Board
end Gauge
end Critical.Shield.Method.Vary
