import Critical.JointOffTapeRead
import FixedMass.PhysicalHeatMultiplierWeight
import FixedMass.PhysicalHeatMultiplierLocality

/-! Initial multiplier as a local function of entry zero of the tape.
Combining two separate tape estimates costs only a uniform constant. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Decay
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 540000



variable {α B t w b c H K : ℝ} {j : ℕ}

theorem larger {F : Tape j → Test} (h : Local F w H b) (hw : 0 < w) (hc : H ≤ K) :
    Local F w K b := by
  constructor
  · intro u x y
    exact (h.decay _ _ _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc (by positivity)) (Real.exp_nonneg _))
  intro R hr z u v he x y hx hy
  exact (h.near R hr z u v he x y hx hy).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (by positivity)) (Real.exp_nonneg _))

theorem difference {F G : Tape j → Test} (h : Local F w H b) (g : Local G w K c)
    (hw : 0 < w) (hh : 0 ≤ H) (hk : 0 ≤ K) :
    Local (fun u => F u - G u) w (2*(H+K)) (min b c) :=
  (larger (h.slower hw hh (min_le_left _ _)) hw (le_add_of_nonneg_right hk)).sub
    (larger (g.slower hw hk (min_le_right _ _)) hw (le_add_of_nonneg_left hh))

def clip (i : Cutoff) (B c : ℝ) (u : Tape 0) : UnitTorusOperator :=
  initialEffectivePotential B i.strength i.ε (c-1) (u 0)

theorem clip_measurable (i : Cutoff) (B c : ℝ) (ht : 0 < t) :
    Measurable (joint (raw ht ∘ clip i B c)) := by
  have hm : Measurable (clip i B c) :=
    (Seed.continuous_potential B i.strength i.ε (c-1)).measurable.comp (measurable_pi_apply 0)
  exact Complex.continuous_re.measurable.comp (measurable_physicalHeatKernelField ht (clip i B c)
    (fun f => hm.apply_continuousLinearMap f))

theorem clip_local (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w B c : ℝ} (i : Cutoff), 0 ≤ B →
      ∀ (hw : 0 < w), w ≤ 1 → 2*(α*w^2) ≤ 1 → w^2*(B/i.ε^2+|c-1|) ≤ 1 →
      Local (raw (mul_pos hα (sq_pos_of_pos hw)) ∘ clip i B c) w C (1/3) := by
  have hg : (0:ℝ) < 1/3 := by norm_num
  obtain ⟨D,hD,hdec⟩ := exists_weighted_physicalHeatMultiplier_le hα hg
  obtain ⟨E,hE,hnear⟩ := exists_physicalHeatSmoothedKernel_multiplier_difference_local hα
    (by norm_num : (0:ℝ) ≤ 2)
  refine ⟨D+E,by positivity,?_⟩
  intro w B c i hB hw hu ht hb
  let ξ (u : Tape 0) := u 0
  have hξ : Measurable ξ := measurable_pi_apply 0
  let U := clampedScreeningInitial hB i.strength i.ε (c-1) ξ hξ
  have hu' (u : Tape 0) : U.operator u = clip i B c u :=
    clampedScreeningInitial_operator_eq hB i.strength i.ε (c-1) ξ hξ u
  let A := B/i.ε^2 + |c-1|
  have ha : 0 ≤ A := by unfold A; positivity
  let ht' := mul_pos hα (sq_pos_of_pos hw)
  constructor
  · intro u x y
    let V := clampedPotential B i.strength i.ε (u 0) - ContinuousMap.const UnitTorus ((c-1:ℝ):ℂ)
    have hv (z : UnitTorus) : ‖V z‖ ≤ A*Real.exp (1/3*(dist z y/w)) := by
      change ‖clampedPotential B i.strength i.ε (u 0) z - ((c-1:ℝ):ℂ)‖ ≤ _
      refine (norm_sub_le _ _).trans ((add_le_add (clampedPotential_abs_le hB _ _ _)
        (Complex.norm_real _).le).trans (le_mul_of_one_le_right ha (Real.one_le_exp (by positivity))))
    have hh := hdec hw hu ht V x y ha hv
    let X := physicalHeatSmoothedKernel ht' (clip i B c u) (x,y)
    refine (Complex.abs_re_le_norm X).trans ?_
    apply le_of_mul_le_mul_left _ (pow_pos hw 6)
    calc
      w^6*‖X‖ = w^2*(w^4*‖X‖) := by ring
      _ ≤ w^2*(D*A*Real.exp (-(1/3*(dist x y/w)))) := mul_le_mul_of_nonneg_left hh (sq_nonneg _)
      _ = D*(w^2*A)*Real.exp (-(1/3*(dist x y/w))) := by ring
      _ ≤ (D+E)*Real.exp (-(1/3*(dist x y/w))) := mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right hD hb).trans (le_add_of_nonneg_right hE)) (Real.exp_nonneg _)
      _ = _ := by rw [inv_pow]; field_simp
  intro R hr z u v he x y hx _
  have hb' : w^2*(U.bound+U.bound) ≤ 2 := by
    change w^2*(A+A) ≤ 2
    change w^2*A ≤ 1 at hb
    linarith only [hb]
  have hu'' : ∀ᵐ a ∂(volume : Measure UnitTorus), a ∈ Metric.closedBall z R →
      U.value (v,a) = U.value (u,a) := by
    filter_upwards with a ha
    change max (-B/i.ε^2) (min (B/i.ε^2) (coupling i.strength i.ε * (v 0 a).re)) - (c-1) =
      max (-B/i.ε^2) (min (B/i.ε^2) (coupling i.strength i.ε * (u 0 a).re)) - (c-1)
    rw [he 0 a ha]
  have hh := hnear hw hu ht hr z x y hx U U u v hb' hu''
  rw [hu',hu'] at hh
  change |(physicalHeatSmoothedKernel ht' (clip i B c u) (x,y)).re -
    (physicalHeatSmoothedKernel ht' (clip i B c v) (x,y)).re| ≤ _
  rw [← Complex.sub_re]
  exact ((Complex.abs_re_le_norm _).trans hh).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD) (by positivity)) (Real.exp_nonneg _))

end Critical.Shield.Alarm.OffBall.Source.Boot
