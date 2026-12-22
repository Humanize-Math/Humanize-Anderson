import Critical.TransitSparseJunction

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseLocalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open ShortTest.ShortAt
variable {n : ℕ} (E : Fin n → Set UnitTorus) (hE : ∀ i, MeasurableSet (E i))
variable (Φ : UnitTorusOperator) (Q : C(UnitTorus,ℝ))

theorem restricted_norm (i : Fin n) {d : ℝ} (hd : 0 ≤ d)
    (hq : ∀ u ∈ E i, |Q u| ≤ d) : ‖restricted E hE Q i‖ ≤ d := by
  refine ContinuousLinearMap.opNorm_le_bound _ hd fun f => ?_
  rw [← Real.norm_of_nonneg hd,← norm_smul d f]
  apply Lp.norm_le_norm_of_ae_le
  let q : C(UnitTorus,ℂ) := ⟨fun u => (Q u : ℂ),Complex.continuous_ofReal.comp Q.continuous⟩
  let g := cellProject (E i) (hE i) f
  change ∀ᵐ u ∂(volume : Measure UnitTorus), ‖torusMultiplication q g u‖ ≤ ‖(d • f) u‖
  filter_upwards [torusMultiplication_coe q g,cellProject_ae _ (hE i) f,Lp.coeFn_smul d f]
    with u hu hf he
  rw [hu,norm_mul,show ‖q u‖ = |Q u| from Complex.norm_real _ |>.trans (Real.norm_eq_abs _),
    show g u = _ from hf,he,Pi.smul_apply,norm_smul,Real.norm_of_nonneg hd]
  by_cases hx : u ∈ E i
  · rw [indicator_of_mem hx]
    exact mul_le_mul_of_nonneg_right (hq u hx) (norm_nonneg _)
  rw [indicator_of_not_mem hx,norm_zero,mul_zero]
  positivity

def forward (i : Fin n) :=
  ∫ x, leg a z E hE Φ i x ∂(volume : Measure UnitTorus)

def marked (T : UnitTorusOperator) (i : Fin n) :=
  b.base^2*((∫ x, side a E hE Φ (T * pull a b z) i x ∂(volume : Measure UnitTorus)) +
    (∫ x, side a E hE Φ (T.adjoint * smooth a b z) i x ∂(volume : Measure UnitTorus)))

theorem forward_nn (i : Fin n) : 0 ≤ forward a z E hE Φ i :=
  integral_nonneg fun _ => norm_nonneg _

theorem marked_nn (T : UnitTorusOperator) (i : Fin n) : 0 ≤ marked a b z E hE Φ T i :=
  mul_nonneg (sq_nonneg _) (add_nonneg (integral_nonneg (fun _ => norm_nonneg _))
    (integral_nonneg (fun _ => norm_nonneg _)))

theorem fee_factor (M t : ℝ) (T : UnitTorusOperator) (i : Fin n) :
    fee a b z E hE Φ Q M t T i = (a.base^2)⁻¹*(M/t)*‖restricted E hE Q i‖ *
      (forward a z E hE Φ i * marked a b z E hE Φ T i) := by
  unfold fee turn marked forward leg side
  ring

theorem total_local (Q' : C(UnitTorus,ℝ)) {M t : ℝ} (hm : 0 ≤ M) (ht : 0 < t)
    (T : UnitTorusOperator) (i : Fin n) (hq : ∀ u ∈ E i, |Q u| ≤ 1) {d f g e : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hQ' : ∀ u ∈ E i, |Q' u| ≤ d)
    (h₁ : forward a z E hE Φ i ≤ (a.base * Real.sqrt e)*f)
    (h₂ : marked a b z E hE Φ T i ≤ (a.base * Real.sqrt e)*g) :
    fee a b z E hE Φ Q M t T i + toll a z E hE Φ Q' M t i ≤
      (M/t*e)*(f*g + d*(f*f)) := by
  have hp := a.base_pos
  have hn := forward_nn a z E hE Φ i
  rw [fee_factor]
  change _ + (a.base^2)⁻¹*(M/t)*‖restricted E hE Q' i‖*(forward a z E hE Φ i)^2 ≤ _
  refine (add_le_add (mul_le_mul
    (mul_le_mul_of_nonneg_left (restricted_norm E hE Q i zero_le_one hq) (by positivity))
    (mul_le_mul h₁ h₂ (marked_nn a b z E hE Φ T i) (by positivity)) (by
      exact mul_nonneg hn (marked_nn a b z E hE Φ T i)) (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_left (restricted_norm E hE Q' i hd hQ') (by positivity))
      (pow_le_pow_left₀ hn h₁ 2) (sq_nonneg _) (by positivity))).trans_eq ?_
  have hh : Real.sqrt e * Real.sqrt e = e := Real.mul_self_sqrt he
  calc
    _ = (M/t*(Real.sqrt e * Real.sqrt e))*(f*g + d*(f*f)) := by
      generalize Real.sqrt e = u
      field_simp
      ring
    _ = _ := by rw [hh]
end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
