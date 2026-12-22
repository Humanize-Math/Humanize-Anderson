import PaperAlignment.CommonPhiDelayedMoment

noncomputable section
namespace Critical.Shield.Prescribed.PhiPlane
open MeasureTheory Set
open scoped ENNReal
set_option maxHeartbeats 600000
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {S : Set Z} {f g F G e : Z → ℝ} {a b c η : ℝ} {p : ℕ}

theorem CenteredSmall.coupled (hp : 0 < p) (hη : 0 ≤ η) (hb : 0 ≤ b)
    (hf : Measurable f) (hg : Measurable g) (he : Measurable e)
    (hf' : CenteredSmall μ S f p 0 η) (hg' : CenteredSmall μ S g p c η)
    (hE : eLpNorm e p (μ.restrict S) ≤ ENNReal.ofReal η)
    (hd : ∀ z, |F z-f z| + |G z-g z| ≤ e z) :
    eLpNorm (fun z => max (F z+b*(G z-c)) 0) p (μ.restrict S) ≤
      ENNReal.ofReal (3*(1+b)*η) := by
  let X := fun z => max (f z+b*(g z-c)) 0
  let Y := (1+b) • e
  have hx : Measurable X :=
    (hf.add (measurable_const.mul (hg.sub measurable_const))).max measurable_const
  have hy : Measurable Y := measurable_const.mul he
  refine le_trans (eLpNorm_mono_real (g:=X+Y) ?_) ?_
  · intro z
    have hu := hd z
    have h₀ := (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans hu
    have h₁ : F z - f z ≤ e z := (le_abs_self _).trans
      ((le_add_of_nonneg_right (abs_nonneg _)).trans hu)
    have h₂ : G z - g z ≤ e z := (le_abs_self _).trans
      ((le_add_of_nonneg_left (abs_nonneg _)).trans hu)
    rw [Real.norm_of_nonneg (le_max_right _ _),Pi.add_apply]
    change _ ≤ max (f z+b*(g z-c)) 0 + (1+b)*e z
    refine max_le ?_ (add_nonneg (le_max_right _ _) (by positivity))
    linarith only [le_max_left (f z+b*(g z-c)) 0,h₁,mul_le_mul_of_nonneg_left h₂ hb]
  refine (eLpNorm_add_le hx.aestronglyMeasurable hy.aestronglyMeasurable
    (by exact_mod_cast hp)).trans ?_
  have hY : eLpNorm Y p (μ.restrict S) ≤ ENNReal.ofReal ((1+b)*η) := by
    unfold Y
    rw [eLpNorm_const_smul, ← ofReal_norm_eq_enorm, Real.norm_of_nonneg (by positivity),
      ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_left' hE _
  rw [show 3*(1+b)*η = 2*(1+b)*η+(1+b)*η by ring,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add (hf'.pair hp hη hb hf hg hg') hY

theorem CenteredSmall.coupled_tail {D : ℝ} {d : ℕ} (hp : 0 < p) (hb : 0 ≤ b)
    (hf : Measurable f) (hg : Measurable g) (he : Measurable e)
    (hX : Measurable (fun z => F z+b*(G z-c)))
    (hf' : CenteredSmall μ S f p 0 (delayTolerance D b d / 2))
    (hg' : CenteredSmall μ S g p c (delayTolerance D b d / 2))
    (hE : eLpNorm e p (μ.restrict S) ≤ ENNReal.ofReal (delayTolerance D b d / 2))
    (hd : ∀ z, |F z-f z| + |G z-g z| ≤ e z) :
    μ.real (S ∩ {z | 1/((d:ℝ)+1) < F z+b*(G z-c)}) ≤ Real.exp (-(D+14)*p) := by
  have hη := delayTolerance_pos D hb d
  have h := hf'.coupled hp (half_pos hη).le hb hf hg he hg' hE hd
  let X := fun z => max (F z+b*(G z-c)) 0
  have ht : eLpNorm ((d+1:ℝ) • X) p (μ.restrict S) ≤ ENNReal.ofReal (Real.exp (-(D+14))) := by
    rw [eLpNorm_const_smul, ← ofReal_norm_eq_enorm, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_left' h _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hc : (d+1:ℝ) * (2*(1+b)*delayTolerance D b d) = Real.exp (-(D+14)) := by
      unfold delayTolerance
      rw [← mul_assoc, mul_div_cancel₀ _ (by positivity)]
    rw [← hc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [mul_nonneg (by positivity : 0 ≤ 1+b) hη.le]
  rw [← zero_add (1/((d:ℝ)+1))]
  apply moment_tail (M:=d) (b:=0) hX
  refine ⟨p,hp,?_⟩
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [mul_div_cancel_right₀ _ hp']
  simp only [sub_zero]
  convert ht using 2
  funext z
  exact mul_comm _ _

end Critical.Shield.Prescribed.PhiPlane
