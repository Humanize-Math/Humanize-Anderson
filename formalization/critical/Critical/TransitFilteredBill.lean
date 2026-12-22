import Critical.TransitFilteredMoments
import Critical.TransitSparseMarked

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFilteredBillInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {Y : Type} [MeasurableSpace Y] {δ : ℝ}
  (a b : Contact Y δ) (z : Y)


namespace Sparse
open Tangent.Even
open scoped ENNReal
local notation "μ" => (volume : Measure UnitTorus)
local instance billProbability : IsProbabilityMeasure (μ) := ⟨by rw [torusVolume4]; norm_num⟩
variable {S : Set Ω} {τ n M E C D : ℝ} {T : Ω → UnitTorusOperator}
local notation "ν" => (Measure.restrict (P : Measure Ω) S)

theorem filtered_bill (ht : 0 < τ) (hm : 0 ≤ M) (he : 0 ≤ E)
    (hT : Bound ν 32 T C) (hD : 0 ≤ D)
    (hc : ∀ x, eLpNorm (fun z => physicalHeatSmoothedKernel ht (T z) x)
        ((2*16:ℕ):ℝ≥0∞) ν ≤ ENNReal.ofReal D)
    (hp : M^2*D + (E*(2*M+E) + 4*Real.exp (-(n^2)/3200)*M*(M+E))*C ≤ B) :
    Bound ν 32 (fun z => readingCost ht n M E (T z)) B := by
  let v := E*(2*M+E) + 4*Real.exp (-(n^2)/3200)*M*(M+E)
  have hv : 0 ≤ v := by unfold v; positivity
  have hh := ((filtered_energy ht hT.measured hD hc).scale (M^2)).add
    (hT.norm.scale v) (by decide)
  rw [Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg hv] at hh
  have hx : (fun z => readingCost ht n M E (T z)) = fun z =>
      M^2 • Real.sqrt (energy ht (T z)) + v • ‖T z‖ := by
    funext z
    unfold readingCost v
    rw [smul_eq_mul,smul_eq_mul,mul_comm (M^2),mul_comm _ ‖T z‖]
  rw [hx]
  exact hh.mono hp

theorem flat_pulse {Y : Ω → ℝ} (h : Bound ν 32 Y B) :
    ∃ p : Pulse P S 16 B, ∀ᵐ z ∂ν, ∀ {R : Set UnitTorus} {c : ℝ}
      {T : UnitTorus → UnitTorusL2}, 1 ≤ c →
      (∀ x, ∀ᵐ u ∂μ, ‖T x u‖ ≤ Y z) → p.dominates R c z T := by
  let F := h.measured.mk Y
  have he : Y =ᵐ[ν] F := h.measured.ae_eq_mk
  have hm : Measurable F := h.measured.stronglyMeasurable_mk.measurable
  have hl : Bound ν 32 F B :=
    ⟨h.pos,hm.aestronglyMeasurable,(eLpNorm_congr_ae he.symm).trans_le h.upper⟩
  let p : Pulse P S 16 B :=
    { pos := h.pos
      order := by decide
      κ := fun _ => 1
      kernel := measurable_const
      finite := integrable_const _
      nonneg := fun _ => zero_le_one
      mass := by simp
      X := fun y _ => ‖F y.1‖
      joint := hm.norm.comp (measurable_fst.comp measurable_fst)
      sign := fun _ _ _ => norm_nonneg _
      bounded := fun z => ⟨‖F z‖,fun _ _ => le_rfl⟩
      moment := fun _ _ => hl.norm.upper }
  refine ⟨p,?_⟩
  filter_upwards [he] with z hz R c T hc ht
  refine .of_forall fun x => ?_
  filter_upwards [ae_restrict_of_ae (ht x)] with u hu
  change _ ≤ c*1*‖F z‖
  exact hu.trans (hz.le.trans ((le_abs_self _).trans (by
    rw [mul_one, Real.norm_eq_abs]
    exact le_mul_of_one_le_left (abs_nonneg _) hc)))

end Sparse

end Gauge.Shot
end Critical.Shield.Method.Vary
