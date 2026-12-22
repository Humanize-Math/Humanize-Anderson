import Critical.AnnulusFrozenCube
import Critical.SpatialRestartTwin

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory
open scoped FixedMass
open Critical.Tangent.Even
local instance spatialRestartJointFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "PT" => UnitTorus × UnitTorus

variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  {p : ℕ} {F : α → (PT) → ℝ} {a r : ℝ}

/-- Uniform estimate of each entry. Joint measurability is allowed to
hold after completion, with an arbitrary law on the two spatial points. -/
structure JointEstimate (μ : Measure α) (p : ℕ) (F : α → (PT) → ℝ) (a : ℝ) : Prop where
  joint : ∀ ν : Measure (PT), IsProbabilityMeasure ν →
    AEStronglyMeasurable (Function.uncurry F) (μ.prod ν)
  point : ∀ t, Bound μ p (fun z => F z t) a

def responseCost (r ℓ : ℝ) (x : UnitTorus) (F : α → (PT) → ℝ) (z : α) : ℝ :=
  (r^8)⁻¹ * ∫ t in cube r ℓ x, ‖F z t‖

omit [IsFiniteMeasure μ] in
theorem JointEstimate.nonneg (h : JointEstimate μ p F a) : 0 ≤ a :=
  (h.point 0).pos

theorem JointEstimate.entries (h : JointEstimate μ p F a) (hp : p ≠ 0) :
    ∀ᵐ z ∂μ, Integrable (fun t => ‖F z t‖) := by
  letI : IsProbabilityMeasure (volume : Measure UnitTorus) :=
    ⟨by rw [torusVolume4]; norm_num⟩
  have hi := Bound.sections hp h.nonneg (h.joint volume inferInstance)
    (fun t => h.point t)
  exact (hi.integral hp).norm.prod_right_ae

theorem JointEstimate.total (h : JointEstimate μ p F a) (hp : p ≠ 0)
    (hr : 0 < r) (ℓ : ℝ) (x : UnitTorus) :
    Bound μ p (responseCost r ℓ x F) ((2*(|ℓ|+1))^4*a) := by
  have hi := Bound.set_average (ρ:=volume) (F:=fun b : α × (PT) => ‖F b.1 b.2‖)
    hp h.nonneg (fun _ hν => (h.joint _ hν).norm) (fun t => (h.point t).norm) (cube r ℓ x)
  refine (hi.scale ((r^8)⁻¹)).mono ?_
  rw [Real.norm_of_nonneg (by positivity),←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ h.nonneg
  rw [inv_mul_le_iff₀ (by positivity)]
  exact cube_volume hr ℓ x

omit [MeasurableSpace α] in
theorem cube_bound {Γ : Type} {ℓ σ : ℝ} {x : UnitTorus}
    {X : (PT) → ℂ} {Y : α → (PT) → ℝ} {Z : Γ → (PT) → ℝ}
    {y : α} {z : Γ} (hr : 0 < r) (hσ : 0 < σ)
    (hy : Integrable (fun t => ‖Y y t‖)) (hz : Integrable (fun t => ‖Z z t‖))
    (hf : ∀ᵐ t ∂(volume.restrict (cube r ℓ x)), ‖X t‖ ≤ σ*(‖Y y t‖ + ‖Z z t‖)) :
    ‖(r^8)⁻¹ * ∫ t in cube r ℓ x, (X t).re‖ / σ ≤
      responseCost r ℓ x Y y + ‖responseCost r ℓ x Z z‖ := by
  apply le_trans _ (add_le_add le_rfl (le_abs_self _))
  rw [div_le_iff₀ hσ, norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (r^8)⁻¹)]
  let c := cube r ℓ x
  have hi : Integrable (fun t => σ*(‖Y y t‖+‖Z z t‖)) (volume.restrict c) :=
    (hy.add hz).integrableOn.const_mul σ
  refine (mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le hi
    (hf.mono fun t ht => (Real.norm_eq_abs _).le.trans ((Complex.abs_re_le_norm _).trans ht)))
    (by positivity : 0 ≤ (r^8)⁻¹)).trans_eq ?_
  rw [integral_const_mul,integral_add hy.integrableOn hz.integrableOn]
  unfold responseCost c
  ring

end Critical.Shield.Method.Vary.Gauge.Shot
