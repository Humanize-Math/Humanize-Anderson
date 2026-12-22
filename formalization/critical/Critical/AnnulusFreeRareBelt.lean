import Critical.AnnulusFreeRareWindow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusRareBeltFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annulusRareBeltSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusRareBeltBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


local notation "c₁" => 256*(1+|M|)


local notation "ℓ₀" => M*Real.log N


open Metric
local notation "π₀" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local instance annulusRareBeltVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩


def middleBand (r ℓ : ℝ) (x : UnitTorus) := View.stripe r x \ FreeSum.patch r ℓ x

theorem middleBand_meas (r ℓ : ℝ) (x : UnitTorus) : MeasurableSet (middleBand r ℓ x) :=
  (measurableSet_ball.prod MeasurableSet.univ).diff (FreeSum.patch_meas _ _ _)

def beltForm (hj : j < endIndex) (hp : GreenSum.Room N θ (GreenSum.roomCost β))
    (t : UnitTorus) (i : C₁) : Op →L[ℝ] ℝ :=
  (rad j)^8 • ((d.exactView hj hp).rawForm t i - d.cellProbe hj t i)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem belt_apply (hj : j < endIndex) (hp : GreenSum.Room N θ (GreenSum.roomCost β))
    (t : UnitTorus) (i : C₁) (T : Op) :
    d.beltForm hj hp t i T =
      ∫ p in middleBand (rad j) (ℓ₀) (tile t i), (Reading.report (d.site hj.le).positive T p).re ∂π₀ := by
  let v := d.exactView hj hp
  have he (p : PT) : (Reading.report (d.site hj.le).positive T p).re =
      (d.site hj.le).S^3 * (v.kernel T p).re := by
    change (((((d.site hj.le).S^3:ℝ):ℂ)) * v.kernel T p).re = _
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  simp_rw [he]
  rw [beltForm,ContinuousLinearMap.smul_apply,smul_eq_mul,ContinuousLinearMap.sub_apply,
    View.rawForm_apply,d.cellProbe_apply hj hp,View.missing_stripe,one_div,inv_order hj,
    integral_const_mul,d.site_time]
  rw [← mul_assoc]
  have hr := d.fit.pos hj.le
  unfold middleBand v
  congr 1
  field_simp
  ring

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem belt_size (hj : j < endIndex) (hp : GreenSum.Room N θ (GreenSum.roomCost β))
    (t : UnitTorus) (i : C₁) (T : Op) :
    ‖d.beltForm hj hp t i T‖ ≤ Shot.readingCost (ℓ₀)*(d.site hj.le).S*‖T‖ := by
  let a := d.site hj.le
  have hu : a.S ≤ 1 := under ((d.radius_upper hj.le).trans (by linarith only [s.pos]))
  have hi := a.positive
  have hc := Reading.report_bound.choose_spec.1
  rw [d.belt_apply]
  refine (norm_setIntegral_le_of_norm_le_const
    (C:=Reading.report_bound.choose*a.S*‖T‖) (measure_lt_top _ _) ?_).trans ?_
  · intro p _
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (Reading.report_bound.choose_spec.2 hi hu T p)
  refine (mul_le_of_le_one_right (by positivity) ((measureReal_mono (subset_univ _)).trans_eq measureReal_univ_eq_one)).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hi.le) (norm_nonneg T)
  exact le_mul_of_one_le_right hc (one_le_pow₀ (by linarith only [abs_nonneg (ℓ₀)]))


private theorem integral_piece {α : Type} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {b c : ℝ} (hb : 0 ≤ b) {V : Set (PT)} (hV : MeasurableSet V)
    (F : PT → α → ℝ) (hF : Measurable (Function.uncurry F))
    (hu : ∀ v ∈ V, Bound ν 2 (F v) b) (hv : (π₀).real V ≤ c) :
    Bound ν 2 (fun z => ∫ v in V, F v z ∂π₀) (c*b) := by
  have h := second_scaled (ν:=π₀) (Y:=F) (B:=(π₀).real V*b) hV hF
    (mul_nonneg measureReal_nonneg hb)
    (fun v hv => by simpa only [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg,smul_eq_mul] using
      (hu v hv).scale ((π₀).real V))
  exact h.mono (mul_le_mul_of_nonneg_right hv hb)

private theorem belt_integral {α : Type} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {b c r ℓ : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hr : 0 < r)
    (x : UnitTorus) (F : PT → α → ℝ) (hF : Measurable (Function.uncurry F))
    (hi : ∀ z, Integrable (fun p => F p z) (π₀))
    (hu : ∀ p : PT, ℓ*r < dist p.1 p.2 → dist p.1 p.2 ≤ A^2*r → Bound ν 2 (F p) b)
    (hv : ∀ p : PT, A^2*r < dist p.1 p.2 → Bound ν 2 (F p) c) :
    Bound ν 2 (fun z => ∫ v in middleBand r ℓ x, F v z ∂π₀)
      (r^8*(2*(|A^2|+1))^4*b + c) := by
  let U := middleBand r ℓ x
  let V := U ∩ FreeSum.patch r (A^2) x
  have hU := middleBand_meas r ℓ x
  have hV : MeasurableSet V := hU.inter (FreeSum.patch_meas _ _ _)
  have he : ∀ z, (∫ p in U, F p z ∂π₀) =
      (∫ p in V, F p z ∂π₀) + (∫ p in U \ V, F p z ∂π₀) := by
    intro z
    rw [integral_diff hV (hi z).integrableOn inter_subset_left]
    ring
  have h₁ := integral_piece hb hV F hF (fun p hp => hu p
    (lt_of_not_ge (fun h => hp.1.2 ⟨hp.1.1.1,h⟩)) hp.2.2)
    ((measureReal_mono (show V ⊆ Shot.cube r (A^2) x from inter_subset_right)).trans
      (Shot.cube_volume hr (A^2) x))
  have h₂ := integral_piece hc (hU.diff hV) F hF (fun p hp => hv p
    (lt_of_not_ge (fun h => hp.2 ⟨hp.1,hp.1.1.1,h⟩)))
    ((measureReal_mono (subset_univ _)).trans_eq measureReal_univ_eq_one)
  change Bound ν 2 (fun z => ∫ v in U, F v z ∂π₀) _
  simp_rw [he]
  rw [one_mul] at h₂
  exact h₁.add h₂ (by decide)

def MiddleReports (hj : j < endIndex) (X : TangentV) (H : ℝ) : Prop :=
  ∀ p : PT, (ℓ₀)*rad j < dist p.1 p.2 → dist p.1 p.2 ≤ A^2*rad j →
    Capped ((ν₀).restrict ((h₀).safe (level s N θ j))) 2
      (fun z => Reading.report (d.site hj.le).positive (d.current hj.le hj.le X z) p) (N^(-80:ℝ)*H)

theorem west_pair (hj : j < endIndex) (ha : 64 ≤ A) (hh : 0 ≤ H)
    (hd : d.WindowDistant hj X)
    (hc : forward (r₀) w.2.1.2.1 X ≠ 0 → (Shot.factor A (r₀) w.2.1.2.1 X) ≤ Real.exp (8*A)*H)
    (p : PT) (hp : A^2*rad j < dist p.1 p.2) :
    Capped ((ν₀).restrict ((h₀).safe (level s N θ j))) 2
      (fun z => Reading.report (d.site hj.le).positive (d.current hj.le hj.le X z) p) (Real.exp (-31*A)*H) := by
  by_cases hv : forward (r₀) w.2.1.2.1 X = 0
  · have he := d.window_idle hj hv
    refine ((Bound.zero (p:=2) (H:=ℂ)).capped.mono
      (show 0 ≤ Real.exp (-31*A)*H by positivity)).major ?_
    filter_upwards [ae_restrict_of_ae he] with z hz
    rw [hz]
    simp [Reading.report,physicalHeatSmoothedKernel]
  have hf₀ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hu : (Shot.factor A (r₀) w.2.1.2.1 X)*Real.exp (-40*A) ≤ Real.exp (-31*A)*H := by
    refine (mul_le_mul_of_nonneg_right (hc hv) (Real.exp_pos _).le).trans ?_
    rw [mul_right_comm _ H,←Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hh
  obtain ⟨Z,hZ,hz⟩ := hd p hp
  have hm := (h₀).safe_meas (s.scheduled d.fit d.small hj.le).bound
  refine ((((hZ.limit (by decide : 2 ≤ 128)).mono_measure Measure.restrict_le_self).capped.weighted hf₀.le ?_).mono hu)
  filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae hz] with z h h'
  exact h' h

theorem belt_read (hj : j < endIndex) (hp : GreenSum.Room N θ (GreenSum.roomCost β))
    (t : UnitTorus) (i : C₁) (ha : 64 ≤ A) (hh : 0 ≤ H)
    (hd : d.WindowDistant hj X)
    (hc : forward (r₀) w.2.1.2.1 X ≠ 0 → (Shot.factor A (r₀) w.2.1.2.1 X) ≤ Real.exp (8*A)*H)
    (hm : d.MiddleReports hj X H) :
    let S := (h₀).safe (level s N θ j)
    let L := d.beltForm hj hp t i
    Capped ((ν₀).restrict S) 2 (fun z => L (d.rowDirection hj.le X z) + L (d.seedEntry hj.le X))
      ((rad j)^8*(2*(|A^2|+1))^4*(N^(-80:ℝ)*H) + Real.exp (-31*A)*H) := by
  intro S L
  let ν := (ν₀).restrict S
  let σ := s.scheduled d.fit d.small hj.le
  let Z := d.current hj.le hj.le X
  have hZ : AEStronglyMeasurable Z ν := d.live_measurable hj.le hj.le X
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

  have hi (z) : Integrable (fun p => F p z) (π₀) :=
    (Complex.continuous_re.comp (continuous_const.mul
      (continuous_physicalHeatSmoothedKernel (Shot.warm_pos (d.site hj.le).positive) (T z)))).integrable_of_hasCompactSupport
      (μ:=π₀) (HasCompactSupport.of_compactSpace _)
  have he (v : PT) {b : ℝ} (hv : Capped ν 2 (fun z =>
      Reading.report (d.site hj.le).positive (Z z) v) b) : Bound ν 2 (F v) b := by
    refine Capped.bound (hv.major ?_) (hme v).aestronglyMeasurable
    filter_upwards [hZ.ae_eq_mk] with z hz
    change ‖(Reading.report (d.site hj.le).positive (hZ.mk Z z) v).re‖ ≤ _
    rw [←hz,Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _
  have hn := zero_lt_one.trans d.fit.positive
  have hs := belt_integral (A:=A) (ℓ:=ℓ₀) (show 0 ≤ N^(-80:ℝ)*H by positivity)
    (show 0 ≤ Real.exp (-31*A)*H by positivity) (d.fit.pos hj.le) (tile t i)
    F hF hi (fun p h₁ h₂ => he p (hm p h₁ h₂))
    (fun p h₁ => he p (d.west_pair hj ha hh hd hc p h₁))
  refine hs.capped.major ?_
  have hS : MeasurableSet S := (h₀).safe_meas σ.bound
  filter_upwards [hZ.ae_eq_mk,ae_restrict_mem hS] with z hz ht
  rw [d.row_direction_at hj.le X z ht,map_sub,sub_add_cancel]
  change ‖L (Z z)‖ ≤ ‖∫ p in middleBand (rad j) (ℓ₀) (tile t i), F p z ∂π₀‖
  rw [hz,d.belt_apply]
  exact le_rfl

end Board
end Gauge
end Critical.Shield.Method.Vary
