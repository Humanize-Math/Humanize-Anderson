import Critical.TangentSlotNearRate
import Critical.TangentSlotNearLaw

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot.Thermal
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Topology Set
open Decay Tangent.Even
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance nearHeatRowsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance nearHeatRowsVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)
local notation "Ends" => UnitTorus × UnitTorus
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
variable {t : ℝ} (ht : 0 < t) (T : Op) (a b : Fn)
variable {r κ : ℝ}



open Board Tangent
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {p : ℕ} {Y L D : ℝ} {M : Z → Op}


variable {R : ℝ} {x y : UnitTorus}

structure HeatRows (μ : Measure Z) (M : Z → Op) (ht : 0 < t) (Y : ℝ) : Prop where
  measured : AEStronglyMeasurable M μ
  nonneg : 0 ≤ Y
  prices : ∀ u, Capped μ 128 (fun z => Reading.report ht (M z) u) Y

variable {ht}

theorem HeatRows.sub {V : Z → Op} (h : HeatRows μ M ht Y) (g : HeatRows μ V ht D) :
    HeatRows μ (fun z => M z-V z) ht (Y+D) := by
  refine ⟨h.measured.sub g.measured,add_nonneg h.nonneg g.nonneg,?_⟩
  intro u
  refine ((h.prices u).sub (g.prices u) (by decide)).major (.of_forall fun z => ?_)
  simp only [Reading.report,physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,
    inner_sub_right,mul_sub,le_refl]

theorem HeatRows.mono {ρ : Measure Z} (h : HeatRows μ M ht Y) (hρ : ρ ≤ μ) :
    HeatRows ρ M ht Y := ⟨h.measured.mono_measure hρ,h.nonneg,fun u =>
      (h.prices u).mono_measure hρ⟩

theorem HeatRows.lift {U : Type} [MeasurableSpace U] {ρ : Measure U} {f : U → Z}
    {S : Set Z} {T : Set U}
    (h : HeatRows (μ.restrict S) M ht Y)
    (hf : MeasurePreserving f ρ μ) (hs : MeasurableSet S) (hu : T ⊆ f ⁻¹' S) :
    HeatRows (ρ.restrict T) (fun u => M (f u)) ht Y :=
  ⟨measurable_marginal hf hs hu h.measured,h.nonneg,fun u =>
    cap_marginal (f:=f) (V:=fun z => Reading.report ht (M z) u) hf hs hu (h.prices u)⟩

variable [IsFiniteMeasure μ]

theorem HeatRows.tested (h : HeatRows μ M ht Y) (hκ : 0 < κ) (hr : 0 < r) (hu : r ≤ 1)
    (hL : 0 ≤ L) (hD : 0 ≤ D)
    {F G : Z → H}
    (hF : ∀ᵐ z ∂μ, LocalLeg (warm_pos ht) (F z) x r κ L)
    (hG : ∀ᵐ z ∂μ, LocalLeg (warm_pos ht) (G z) y r κ D) :
    Capped μ 128 (fun z => ((t^3:ℝ):ℂ)*⟪F z,M z (G z)⟫_ℂ)
      ((L*D)*(radialCost hκ * r^4*Y)) := by
  let V := h.measured.mk M
  have he : V =ᵐ[μ] M := h.measured.ae_eq_mk.symm
  have hc := pow_nonneg ht.le 3
  refine random_pair (warm_pos ht) (by decide : (64:ℕ) ≠ 0) h.measured.stronglyMeasurable_mk hc
    h.nonneg ?_ hκ hr hu x y hL hD ?_
  · intro u
    have hu' : Continuous (fun Q : Op =>
        t^3*‖physicalHeatSmoothedKernel (warm_pos ht) Q u‖) :=
      continuous_const.mul (continuous_const.inner (continuous_id.clm_apply continuous_const)).norm
    refine ((h.prices u).major ?_).bound
      (hu'.comp_stronglyMeasurable h.measured.stronglyMeasurable_mk).aestronglyMeasurable
    filter_upwards [he] with z hz
    change ‖t^3*‖physicalHeatSmoothedKernel (warm_pos ht) (V z) u‖‖ ≤ _
    rw [hz,Real.norm_of_nonneg (mul_nonneg hc (norm_nonneg _)),
      Reading.report,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc]
  filter_upwards [he,hF,hG] with z hz hf hg
  obtain ⟨f,hf,hf'⟩ := hf
  obtain ⟨g,hg,hg'⟩ := hg
  refine ⟨f,g,hf,hg,?_⟩
  dsimp only
  change _ ≤ t^3 * ‖⟪_,V z _⟫_ℂ‖
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hc,hz,hf',hg']

theorem HeatRows.suppressed (h : HeatRows μ M ht Y)
    (hl : ∀ u : Ends, dist u.1 x + dist u.2 y < R/1000 →
      Capped μ 128 (fun z => Reading.report ht (M z) u) (quietRate κ R r*Y))
    (hκ : 0 < κ) (hr : 0 < r) (hu : r ≤ 1) (hL : 0 ≤ L) (hD : 0 ≤ D)
    {F G : Z → H}
    (hF : ∀ᵐ z ∂μ, LocalLeg (warm_pos ht) (F z) x r κ L)
    (hG : ∀ᵐ z ∂μ, LocalLeg (warm_pos ht) (G z) y r κ D) :
    Capped μ 128 (fun z => ((t^3:ℝ):ℂ)*⟪F z,M z (G z)⟫_ℂ)
      ((L*D)*(radialCost (half_pos hκ) * r^4*(quietRate κ R r*Y))) :=
  screen_located ht (by decide : (64:ℕ) ≠ 0) h.measured h.nonneg x y h.prices hl hκ hr hu hL hD hF hG

end Critical.Shield.Method.Vary.Gauge.Shot.Thermal

