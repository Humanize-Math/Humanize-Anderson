import PaperAlignment.ShapeChordSquare
import Critical.WardBound

/-! Four measured values determine integrable cubic coefficients.
Null sets are allowed to depend on the evaluation parameter. -/
noncomputable section
namespace Critical.Shield.Method.Vary.ShapeGauges.Six
open Filter MeasureTheory Set PAM4D FixedMass Modes
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 600000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : ℝ → Ω → ℂ} {u : Ω → Fin 4 → ℂ}

theorem integrable_coefficients
    (he : ∀ t ∈ Icc (0:ℝ) 1, F t =ᵐ[μ] fun z => eval (u z) t)
    (hi : ∀ t ∈ Icc (0:ℝ) 1, Integrable (F t) μ) :
    ∀ i, Integrable (fun z => u z i) μ := by
  have ha := hi 0 (by constructor <;> norm_num)
  have hb := hi (1/3) (by constructor <;> norm_num)
  have hc := hi (2/3) (by constructor <;> norm_num)
  have hd := hi 1 (by constructor <;> norm_num)
  have he' : ∀ᵐ z ∂μ, F 0 z = eval (u z) 0 ∧ F (1/3) z = eval (u z) (1/3) ∧
      F (2/3) z = eval (u z) (2/3) ∧ F 1 z = eval (u z) 1 :=
    (he _ (by constructor <;> norm_num)).and ((he _ (by constructor <;> norm_num)).and
      ((he _ (by constructor <;> norm_num)).and (he _ (by constructor <;> norm_num))))
  intro i
  fin_cases i
  · apply ha.congr
    filter_upwards [he'] with z hz
    simp [hz.1,eval_explicit]
  · have hh := (((ha.const_mul (-11/2:ℂ)).add (hb.const_mul 9)).add
      (hc.const_mul (-9/2:ℂ))).add hd
    apply hh.congr
    filter_upwards [he'] with z hz
    simp only [Pi.add_apply,hz.1,hz.2.1,hz.2.2.1,hz.2.2.2]
    norm_num [eval_explicit]
    ring_nf <;> rfl
  · have hh := (((ha.const_mul 9).add (hb.const_mul (-45/2:ℂ))).add
      (hc.const_mul 18)).add (hd.const_mul (-9/2:ℂ))
    apply hh.congr
    filter_upwards [he'] with z hz
    simp only [Pi.add_apply,hz.1,hz.2.1,hz.2.2.1,hz.2.2.2]
    norm_num [eval_explicit]
    ring_nf <;> rfl
  · have hh := (((ha.const_mul (-9/2:ℂ)).add (hb.const_mul (27/2:ℂ))).add
      (hc.const_mul (-27/2:ℂ))).add (hd.const_mul (9/2:ℂ))
    apply hh.congr
    filter_upwards [he'] with z hz
    simp only [Pi.add_apply,hz.1,hz.2.1,hz.2.2.1,hz.2.2.2]
    norm_num [eval_explicit]
    ring_nf <;> rfl

theorem poly_mean
    (he : ∀ t ∈ Icc (0:ℝ) 1, F t =ᵐ[μ] fun z => eval (u z) t)
    (hi : ∀ t ∈ Icc (0:ℝ) 1, Integrable (F t) μ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∫ z, F t z ∂μ = eval (fun i => ∫ z, u z i ∂μ) t := by
  rw [integral_congr_ae (he t ht)]
  unfold eval
  rw [integral_finset_sum]
  · simp_rw [integral_const_mul]
  · exact fun i _ => (integrable_coefficients he hi i).const_mul _

end Critical.Shield.Method.Vary.ShapeGauges.Six
end