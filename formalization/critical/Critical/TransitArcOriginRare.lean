import Critical.TransitArcOriginNear
import Critical.AnnulusEvenCore

noncomputable section
namespace Critical.Tangent.Even
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option maxHeartbeats 175000

variable {α H G : Type*} [MeasurableSpace α] [NormedAddCommGroup H] [NormedAddCommGroup G]
  {μ : Measure α} {p : ℕ} {f : α → H} {g : α → G} {B C : ℝ}

namespace Bound


theorem event_mean_four [IsProbabilityMeasure μ] [NormedSpace ℝ H] (h : Bound μ 4 f B)
    (S : Set α) :
    ‖∫ z in S, f z ∂μ‖ ≤ Real.sqrt (μ.real S) * B := by
  have hh := h.limit (by decide : 2 ≤ 4)
  have hh' := hh.mono_measure (Measure.restrict_le_self (s:=S))
  have ha : MemLp (fun z => ‖f z‖) 2 (μ.restrict S) := by simpa using hh'.norm.mem
  have hb : MemLp (fun _ => (1:ℝ)) 2 (μ.restrict S) := memLp_const _
  have ht := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f:=fun _ => (1:ℝ)) (g:=fun t => ‖f t‖)
    (.of_forall fun _ => zero_le_one) (.of_forall fun _ => norm_nonneg _)
      (by simpa using hb) (by simpa using ha)
  simp only [one_mul,Real.rpow_two,one_pow,integral_const,smul_eq_mul,mul_one,
    ← Real.sqrt_eq_rpow,Measure.real,Measure.restrict_apply_univ] at ht
  exact ((norm_integral_le_integral_norm f).trans ht).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨h.pos,hh'.moment (by decide)⟩)
      (Real.sqrt_nonneg _))

end Bound

end Critical.Tangent.Even

namespace Critical.Tangent.Cubic.Warm
open MeasureTheory Even
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {s b A σ : ℝ} {X Y : Ω → ℂ} {E : Set Ω}

theorem sparse_split {L J : ℝ} (hm : MeasurableSet E)
    (hx : Integrable X μ) (hy : Integrable Y μ)
    (hu : Capped μ 4 X L) (hv : Capped μ 4 Y L)
    (hq : Capped μ 4 (Eᶜ.indicator (Y-X)) J) :
    ‖avg μ Y - avg μ X‖ ≤ Real.sqrt (μ.real E)*(L+L)+J := by
  have hf : Integrable (Y-X) μ := hy.sub hx
  have he := ((hv.sub hu (by decide)).bound hf.1).event_mean_four E
  have hr := hq.mean (by decide)
  rw [integral_indicator hm.compl] at hr
  rw [avg,avg,←integral_sub hy hx]
  change ‖∫ z, (Y-X) z ∂μ‖ ≤ _
  rw [←integral_add_compl hm hf]
  exact (norm_add_le _ _).trans (add_le_add he hr)

theorem sparse_price (hs : 0 < s) (hσ : 0 ≤ σ) (hb : 3 ≤ Real.exp (b*A))
    (hm : MeasurableSet E) (he : μ.real E ≤ Real.exp (-(8*b)*A))
    (hx : Integrable X μ) (hy : Integrable Y μ)
    (hu : Capped μ 4 X (σ*Real.exp (b*A)/s^3))
    (hv : Capped μ 4 Y (σ*Real.exp (b*A)/s^3))
    (hq : Capped μ 4 (Eᶜ.indicator (Y-X)) (σ*Real.exp (-(2*b)*A)/s^3)) :
    ‖avg μ Y - avg μ X‖ ≤ σ*Real.exp (-b*A)/s^3 := by
  have h₁ : Real.sqrt (μ.real E) ≤ Real.exp (-(4*b)*A) := by
    refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,he.trans_eq ?_⟩
    rw [sq,←Real.exp_add]
    congr 1
    ring
  have ha : 0 ≤ b*A := Real.exp_le_exp.mp (by rw [Real.exp_zero]; linarith only [hb])
  have h₂ : Real.exp (-(4*b)*A)*Real.exp (b*A) ≤ Real.exp (-(2*b)*A) := by
    rw [←Real.exp_add,Real.exp_le_exp]
    linarith only [ha]
  have h₃ : 3*Real.exp (-(2*b)*A) ≤ Real.exp (-b*A) := by
    refine (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le).trans_eq ?_
    rw [←Real.exp_add]
    congr 1
    ring
  refine (sparse_split hm hx hy hu hv hq).trans ?_
  rw [←add_div,←mul_div_assoc,←add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have he' := (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos (b*A)).le).trans h₂
  linarith only [mul_le_mul_of_nonneg_left he' hσ,mul_le_mul_of_nonneg_left h₃ hσ]

end Critical.Tangent.Cubic.Warm
