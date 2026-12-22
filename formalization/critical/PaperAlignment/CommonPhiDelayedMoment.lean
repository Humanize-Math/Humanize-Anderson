import PaperAlignment.CommonPhiPriorMoment

noncomputable section
namespace Critical.Shield.Prescribed.PhiPlane
open MeasureTheory Set
open scoped ENNReal
set_option maxHeartbeats 480000
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {S : Set Z} {f g : Z → ℝ} {a b c η : ℝ} {p : ℕ}

/-- The expectation is taken over all samples. Only the centered
fluctuation uses the good prefix. -/
def CenteredSmall (μ : Measure Z) (S : Set Z) (f : Z → ℝ) (p : ℕ) (a η : ℝ) : Prop :=
  (∫ z, f z ∂μ) ≤ a + η ∧
  eLpNorm (fun z => f z - ∫ y, f y ∂μ) p (μ.restrict S) ≤ ENNReal.ofReal η

private theorem scale_bound {ν : Measure Z} {d : ℝ} (hd : 0 ≤ d)
    (hf : eLpNorm f p ν ≤ ENNReal.ofReal η) :
    eLpNorm (d • f) p ν ≤ ENNReal.ofReal (d*η) := by
  rw [eLpNorm_const_smul, ← ofReal_norm_eq_enorm, Real.norm_of_nonneg hd,
    ENNReal.ofReal_mul hd]
  exact mul_le_mul_left' hf _

theorem CenteredSmall.positive (hp : 0 < p) (hη : 0 ≤ η) (hf : Measurable f)
    (h : CenteredSmall μ S f p a η) :
    eLpNorm (fun z => max (f z-a) 0) p (μ.restrict S) ≤ ENNReal.ofReal (2*η) := by
  let T := fun z => f z - ∫ y, f y ∂μ
  have ht : Measurable T := hf.sub measurable_const
  have hn : (1:ℝ≥0∞) ≤ p := by exact_mod_cast hp
  have hc : eLpNorm (fun _ : Z => η) p (μ.restrict S) ≤ ENNReal.ofReal η := by
    refine (eLpNorm_mono_measure _ (Measure.restrict_le_self)).trans ?_
    rw [eLpNorm_const _ (zero_lt_one.trans_le hn).ne' (NeZero.ne μ),
      measure_univ, ENNReal.one_rpow, mul_one, ← ofReal_norm_eq_enorm, Real.norm_of_nonneg hη]
  refine le_trans (eLpNorm_mono_real (g:= (fun z => ‖T z‖) + (fun _ => η)) ?_) ?_
  · intro z
    rw [Real.norm_of_nonneg (le_max_right _ _),Pi.add_apply,Real.norm_eq_abs]
    refine max_le ?_ (add_nonneg (abs_nonneg _) hη)
    have h₀ : f z - (∫ y, f y ∂μ) ≤ |T z| := le_abs_self _
    linarith only [h.1,h₀]
  refine (eLpNorm_add_le ht.norm.aestronglyMeasurable aestronglyMeasurable_const hn).trans ?_
  rw [eLpNorm_norm, two_mul, ENNReal.ofReal_add hη hη]
  exact add_le_add h.2 hc

theorem CenteredSmall.pair (hp : 0 < p) (hη : 0 ≤ η) (hb : 0 ≤ b)
    (hf : Measurable f) (hg : Measurable g)
    (hf' : CenteredSmall μ S f p 0 η) (hg' : CenteredSmall μ S g p c η) :
    eLpNorm (fun z => max (f z+b*(g z-c)) 0) p (μ.restrict S) ≤
      ENNReal.ofReal (2*(1+b)*η) := by
  let F := fun z => max (f z-0) 0
  let G := fun z => max (g z-c) 0
  have hF : Measurable F := (hf.sub measurable_const).max measurable_const
  have hG : Measurable G := (hg.sub measurable_const).max measurable_const
  have hG' : Measurable (b • G) := measurable_const.mul hG
  refine le_trans (eLpNorm_mono_real (g:=F+b • G) ?_) ?_
  · intro z
    rw [Real.norm_of_nonneg (le_max_right _ _), Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact max_le (add_le_add (by simp [F])
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
      (add_nonneg (le_max_right _ _) (mul_nonneg hb (le_max_right _ _)))
  refine (eLpNorm_add_le hF.aestronglyMeasurable hG'.aestronglyMeasurable
    (by exact_mod_cast hp)).trans ?_
  rw [show 2*(1+b)*η = 2*η+b*(2*η) by ring, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (hf'.positive hp hη hf) (scale_bound hb (hg'.positive hp hη hg))

def delayTolerance (D b : ℝ) (d : ℕ) := Real.exp (-(D+14)) / ((d+1:ℝ)*(2*(1+b)))

theorem delayTolerance_pos (D : ℝ) (hb : 0 ≤ b) (d : ℕ) : 0 < delayTolerance D b d := by
  unfold delayTolerance
  positivity

theorem CenteredSmall.pair_tail {D : ℝ} {d : ℕ} (hp : 0 < p) (hb : 0 ≤ b)
    (hf : Measurable f) (hg : Measurable g)
    (hf' : CenteredSmall μ S f p 0 (delayTolerance D b d))
    (hg' : CenteredSmall μ S g p c (delayTolerance D b d)) :
    μ.real (S ∩ {z | 1/((d:ℝ)+1) < f z+b*(g z-c)}) ≤ Real.exp (-(D+14)*p) := by
  have h := hf'.pair hp (delayTolerance_pos D hb d).le hb hf hg hg'
  have ht := scale_bound (by positivity : 0 ≤ (d+1:ℝ)) h
  have hsm : Measurable (fun z => f z+b*(g z-c)) :=
    hf.add (measurable_const.mul (hg.sub measurable_const))
  rw [← zero_add (1/((d:ℝ)+1))]
  apply moment_tail (M:=d) (b:=0) hsm
  refine ⟨p,hp,?_⟩
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [mul_div_cancel_right₀ _ hp']
  have he : (d+1:ℝ) * (2*(1+b)*delayTolerance D b d) = Real.exp (-(D+14)) := by
    unfold delayTolerance
    rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)]
  rw [he] at ht
  simp only [sub_zero]
  convert ht using 2
  funext z
  exact mul_comm _ _

end Critical.Shield.Prescribed.PhiPlane
