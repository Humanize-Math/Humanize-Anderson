import Critical.AnnulusFreeCheckedArcs

noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory
open scoped ENNReal NNReal
set_option maxHeartbeats 320000

variable {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
  {μ : Measure Ω} {ν : Measure Γ} {B : ℝ} {Y : Γ → Ω → ℝ}

theorem second_power_formula (X : Ω → ℝ) :
    (eLpNorm X 2 μ)^(2:ℝ) = ∫⁻ z, ‖X z‖ₑ ^ (2:ℝ) ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (μ:=μ) (f:=X)
    (show (2:ℝ≥0) ≠ 0 by norm_num)

theorem second_average [IsProbabilityMeasure ν] [SFinite μ]
    (hm : Measurable (Function.uncurry Y)) (hn : 0 ≤ B)
    (hy : ∀ t, eLpNorm (Y t) 2 μ ≤ ENNReal.ofReal B) :
    Even.Bound μ 2 (fun z => ∫ t, Y t z ∂ν) B := by
  refine ⟨hn,hm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable,?_⟩
  simp only [Nat.cast_ofNat]
  refine (ENNReal.rpow_le_rpow_iff (show (0:ℝ)<2 by norm_num)).mp ?_
  rw [second_power_formula]
  have hi (z : Ω) : Measurable (fun t => Y t z) :=
    hm.comp (measurable_id.prodMk measurable_const)
  have he (z : Ω) : ‖∫ t, Y t z ∂ν‖ₑ ^ (2:ℝ) ≤
      ∫⁻ t, ‖Y t z‖ₑ ^ (2:ℝ) ∂ν := by
    rw [← second_power_formula (fun t => Y t z)]
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    rw [← eLpNorm_one_eq_lintegral_enorm]
    exact eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) (hi z).aestronglyMeasurable
  refine (lintegral_mono he).trans ?_
  have h : Measurable (Function.uncurry (fun t z => ‖Y t z‖ₑ ^ (2:ℝ))) :=
    hm.enorm.pow_const _
  rw [← lintegral_lintegral_swap (μ:=ν) (ν:=μ) h.aemeasurable]
  have ht (t : Γ) : (∫⁻ z, ‖Y t z‖ₑ ^ (2:ℝ) ∂μ) ≤
      (ENNReal.ofReal B)^(2:ℝ) := by
    rw [← second_power_formula (Y t)]
    exact ENNReal.rpow_le_rpow (hy t) (by norm_num)
  exact (lintegral_mono ht).trans_eq (by simp)

theorem second_scaled [IsFiniteMeasure ν] [SFinite μ]
    {U : Set Γ} (hu : MeasurableSet U)
    (hm : Measurable (Function.uncurry Y)) (hn : 0 ≤ B)
    (hy : ∀ t ∈ U, Even.Bound μ 2 (fun z => ν.real U * Y t z) B) :
    Even.Bound μ 2 (fun z => ∫ t in U, Y t z ∂ν) B := by
  by_cases he : ν U = 0
  · have hh (z) : (∫ t in U, Y t z ∂ν) = 0 := by
      rw [Measure.restrict_eq_zero.mpr he,integral_zero_measure]
    simp_rw [hh]
    exact ⟨hn,measurable_const.aestronglyMeasurable, by simp⟩
  let ρ := (ν U)⁻¹ • ν.restrict U
  haveI : IsProbabilityMeasure ρ := by
    constructor
    simp only [ρ, Measure.smul_apply,Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter,smul_eq_mul]
    exact ENNReal.inv_mul_cancel he (measure_ne_top _ _)
  let F (t : Γ) (z : Ω) := ν.real U * U.indicator (fun a => Y a z) t
  have hc : Measurable (Function.uncurry F) := by
    have eq : Function.uncurry F = fun p : Γ × Ω =>
        ν.real U * (Prod.fst ⁻¹' U).indicator (Function.uncurry Y) p := rfl
    rw [eq]
    exact measurable_const.mul (hm.indicator (measurable_fst hu))
  have ha (t : Γ) : eLpNorm (F t) 2 μ ≤ ENNReal.ofReal B := by
    by_cases h : t ∈ U
    · simp only [F,Set.indicator_of_mem h]
      simpa only [Nat.cast_ofNat] using (hy t h).upper
    simp [F,Set.indicator_of_not_mem h]
  have hx (z) : (∫ t, F t z ∂ρ) = ∫ t in U, Y t z ∂ν := by
    unfold ρ
    rw [integral_smul_measure]
    unfold F
    rw [integral_const_mul, setIntegral_indicator hu, Set.inter_self,
        ENNReal.toReal_inv,smul_eq_mul,← mul_assoc,Measure.real,
        inv_mul_cancel₀ (ENNReal.toReal_pos he (measure_ne_top _ _)).ne',one_mul]
  have hb := second_average (ν:=ρ) (Y:=F) hc hn ha
  simpa only [hx] using hb

end Critical.Tangent.FreeSum

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFreeRareDoubleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annulusFreeRareDoubleSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFreeRareDoubleBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open Metric

open Even FreeSum

local notation "ℓ₀" => M*Real.log N





def TightPair (hj : j < endIndex) (X : TangentV) (t : UnitTorus) (i : C₁)
    (r : ℝ) : Prop :=
  let Z := (h₀).safe (level s N θ j)
  Capped ((Twin.law (ν₀) (d.localRead_le hj t i)).restrict (Z ×ˢ Z)) 2
    (fun p => d.cellProbe hj t i (d.current hj.le hj.le X p.1 -
      d.current hj.le hj.le X p.2)) r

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
    (hu : ∀ v ∈ Shot.cube r ℓ x, Bound ν 2 (F v) b) :
    Capped ν 2 (fun z => (r^8)⁻¹ * ∫ v in Shot.cube r ℓ x, F v z)
      ((2*(|ℓ|+1))^4*b) := by
  let U := Shot.cube r ℓ x
  have hU : MeasurableSet U :=
    (measurableSet_lt (measurable_fst.dist (measurable_const (a:=x))) measurable_const).inter
      (measurableSet_le (measurable_fst.dist measurable_snd) measurable_const)
  have ha := second_scaled (ν:=(volume : Measure PT)) (Y:=F)
    (B:=(volume : Measure PT).real U*b) hU hF
    (mul_nonneg measureReal_nonneg hb)
    (fun v hv => by simpa only [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg,smul_eq_mul] using
      (hu v hv).scale ((volume : Measure PT).real U))
  have hg := (ha.scale (r^8)⁻¹).mono (C:=(2*(|ℓ|+1))^4*b) (by
    rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Shot.cube_volume hr (ℓ) (x)) hb) (by positivity : 0 ≤ (r^8)⁻¹)).trans_eq ?_
    rw [←mul_assoc,←mul_assoc,inv_mul_cancel₀ (by positivity),one_mul])
  exact hg.capped

/-- A bound for the actual kernel at every pair in a cell yields a bound
for the saved scalar observable on the same pair of tapes. -/
theorem tight_average (hj : j < endIndex) (X : TangentV) (t : UnitTorus) (i : C₁)
    {b : ℝ} (hb : 0 ≤ b) (hm : 1 ≤ ℓ₀)
    (hs : let S := (h₀).safe (level s N θ j)
          let ν := (Twin.law (ν₀) (d.localRead_le hj t i)).restrict (S ×ˢ S)
          ∀ p : PT, dist p.1 (tile t i) ≤ 3/2*((ℓ₀)*rad j) →
            dist p.2 (tile t i) ≤ 3/2*((ℓ₀)*rad j) →
            Capped ν 2 (fun z =>
              Reading.report (d.site hj.le).positive (d.current hj.le hj.le X z.1) p -
                Reading.report (d.site hj.le).positive (d.current hj.le hj.le X z.2) p) b) :
    d.TightPair hj X t i ((2*(|ℓ₀|+1))^4*b) := by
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
  have hu : ∀ v ∈ U, Bound ν 2 (F v) b := by
    intro v hv
    have hc : rad j ≤ (ℓ₀)*rad j := le_mul_of_one_le_left hr.le hm
    have hv₁ : dist v.1 (tile t i) < rad j / 2 := hv.1
    have hv₂ : dist v.2 (tile t i) ≤ (ℓ₀)*rad j + rad j/2 := by
      refine (dist_triangle v.2 v.1 _).trans (add_le_add ?_ hv₁.le)
      rw [dist_comm]; exact hv.2
    have he : Capped ν 2 (F v) b := by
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
    exact he.bound (hme v).aestronglyMeasurable
  have hx := cube_from_cells hb hr (ℓ:=ℓ₀) (tile t i) F hF hu
  refine hx.major ?_
  filter_upwards [hZ.ae_eq_mk] with z hz
  change ‖d.cellProbe hj t i (Z z)‖ ≤ ‖d.cellProbe hj t i (hZ.mk Z z)‖
  rw [hz]

theorem idle_tight (hj : j < endIndex) (X : TangentV) (t : UnitTorus) (i : C₁)
    (hx : forward (r₀) w.2.1.2.1 X = 0)
    {r : ℝ} (hr : 0 ≤ r) : d.TightPair hj X t i r := by
  have ht : Capped ν₀ 256 (fun z => (h₀).tangentJet (level s N θ j) z
      (forward (r₀) w.2.1.2.1 X)) 0 := by
    simpa only [hx,map_zero] using (Bound.zero (μ:=ν₀) (p:=256) (H:=Op)).capped
  have h : Capped ν₀ 256 (d.current hj.le hj.le X) 0 := by
    simpa only [hx,norm_zero,mul_zero,add_zero] using d.current_256 hj.le hj.le X ht
      (d.idle_charge hx hj.le _ (s.scheduled d.fit d.small hj.le).bound)
  obtain ⟨Y,hY,he⟩ := h
  have he₀ := hY.upper
  rw [ENNReal.ofReal_zero,nonpos_iff_eq_zero] at he₀
  have hZ := (eLpNorm_eq_zero_iff hY.measured (by norm_num : (256:ℝ≥0∞) ≠ 0)).mp (by
    simpa only [Nat.cast_ofNat] using he₀)
  have he' : d.current hj.le hj.le X =ᵐ[ν₀] 0 := by
    filter_upwards [he,hZ] with z h₁ h₂
    exact norm_le_zero_iff.mp (h₁.trans_eq h₂)
  let e := d.localRead_le hj t i
  refine ((Bound.zero (p:=2) (H:=ℝ)).capped.mono hr).major ?_
  filter_upwards [ae_restrict_of_ae ((Twin.first (ν₀) e).quasiMeasurePreserving.ae he'),
    ae_restrict_of_ae ((Twin.second (ν₀) e).quasiMeasurePreserving.ae he')] with z h₁ h₂
  rw [h₁,h₂]
  simp

end Board
end Gauge
end Critical.Shield.Method.Vary
