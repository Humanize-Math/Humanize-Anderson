import Critical.TransitSparsePulse

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseProjectionInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


namespace Sparse.Pulse
open Tangent.Even ShortTest.ShortAt
local notation "μ" => (volume : Measure UnitTorus)

variable {S : Set Ω} {n : ℕ} (p : Pulse P S n B)

def dominates (E : Set UnitTorus) (c : ℝ) (z : Ω) (T : UnitTorus → UnitTorusL2) :=
  ∀ᵐ x ∂μ, ∀ᵐ u ∂(μ).restrict E, ‖T x u‖ ≤ c*p.κ x*p.X (z,x) u

private theorem mul_integrable {κ f : UnitTorus → ℝ} (hκ : Measurable κ)
    (hi : Integrable κ (μ)) (hn : ∀ x, 0 ≤ κ x) (hm : Measurable f)
    (hs : ∀ x, 0 ≤ f x) {d : ℝ} (hd : ∀ x, f x ≤ d) :
    Integrable (fun x => κ x * f x) (μ) := by
  refine (hi.mul_const d).mono' (hκ.mul hm).aestronglyMeasurable ?_
  exact .of_forall fun x => (Real.norm_of_nonneg (mul_nonneg (hn x) (hs x))).trans_le
    (mul_le_mul_of_nonneg_left (hd x) (hn x))

private theorem slice_integrable {κ : UnitTorus → ℝ} (hκ : Measurable κ)
    (hi : Integrable κ (μ)) (hn : ∀ x, 0 ≤ κ x) (f : Ω → UnitTorus → ℝ)
    (hm : Measurable (Function.uncurry f)) (hs : ∀ z x, 0 ≤ f z x)
    (hd : ∀ z, ∃ d : ℝ, ∀ x, f z x ≤ d) (z : Ω) :
    Integrable (fun x => κ x * f z x) (μ) := by
  obtain ⟨d,h⟩ := hd z
  exact mul_integrable hκ hi hn (hm.comp (measurable_const.prodMk measurable_id)) (hs z) h

theorem weighted_integrable (E : Set UnitTorus) (z : Ω) :
    Integrable (fun x => p.κ x*p.row E z x) (μ) :=
  slice_integrable p.kernel p.finite p.nonneg (p.row E) (p.row_meas E)
    (fun z x => rms_nn E (p.X (z,x))) (p.limit E) z

theorem response_eq (E : Set UnitTorus) (z : Ω) :
    p.response E z = ∫ x, p.κ x*p.row E z x ∂μ := by
  rw [response,reference,integral_withDensity_eq_integral_toReal_smul p.kernel.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (.of_forall fun x => by
    simp only [ENNReal.toReal_ofReal (p.nonneg x),smul_eq_mul])

theorem controls {E : Set UnitTorus} (hE : MeasurableSet E) {c : ℝ} (hc : 0 ≤ c)
    {z : Ω} {T : UnitTorus → UnitTorusL2} (he : p.dominates E c z T) :
    (∫ x, ‖cellProject E hE (T x)‖ ∂μ) ≤ c*Real.sqrt ((μ).real E)*p.response E z := by
  rw [p.response_eq,← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    ((p.weighted_integrable E z).const_mul _) ?_
  filter_upwards [he] with x hx
  obtain ⟨d,hd⟩ := p.bounded z
  have hm : Measurable (p.X (z,x)) := p.joint.comp (measurable_const.prodMk measurable_id)
  refine (projected_norm hE (T x) hm (p.sign z x) ⟨d,hd x⟩
    (mul_nonneg hc (p.nonneg x)) hx).trans_eq ?_
  unfold row
  ring

end Sparse.Pulse


end Gauge.Shot
end Critical.Shield.Method.Vary
