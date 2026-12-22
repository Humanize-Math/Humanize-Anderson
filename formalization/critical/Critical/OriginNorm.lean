import Critical.OriginSecant

/-! The variance of the full cubic field at the base point has
the correct order. The estimate includes the degree-six term. -/
noncomputable section
namespace Critical.Tangent.Origin
open Filter Topology
set_option maxHeartbeats 370000

variable {N A L θ g t C H J ℓ M d w a : ℝ}

open PAM4D FixedMass Modes TwoLoop TwoLoop.Return
variable {φ : UnitTorusMollifier} {Q G : KineticMatrix} {ε c : ℝ}


open Trajectory.FirstContact.Outer MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {i j : Cutoff} {h : ℝ}
local notation "μ" => (P : Measure Ω)

theorem Small.amplitude (hs : Small t g ℓ) : g*ℓ^2 ≤ 1 := by
  have he : g*t^4 ≤ 1 := by
    simpa only [pow_zero,inv_one] using hs.reduce (by decide : 4+0 ≤ 30)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hs.lower)
    hs.upper 2) hs.positive.le).trans (by rwa [← pow_mul])

theorem corrected_size (hs : Small t g ℓ)
    (hb : (contractions φ Q ε ℓ c).Bounds C t g ℓ d) :
    varianceCurve φ Q ε ℓ c g a w 0 ≤ 10*g^2 := by
  let p := contractions φ Q ε ℓ c
  have h₄ : g^2*t^4 ≤ 1 := by
    simpa only [pow_zero,inv_one] using hs.shrink (by decide : 4+0 ≤ 30)
  have h₅ : g^2*t^5 ≤ 1 := by
    simpa only [pow_zero,inv_one] using hs.shrink (by decide : 5+0 ≤ 30)
  have hx : (g^2)^2*p.B ≤ g^2 := by
    have hh := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb.B) (sq_nonneg (g^2))
    exact hh.trans (by linarith only [mul_le_mul_of_nonneg_left h₄ (sq_nonneg g)])
  have he : 4*p.zero*(g^2*p.linear g) ≤ 8*g^2 := by
    refine (le_abs_self _).trans ?_
    simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4),abs_of_nonneg (sq_nonneg g)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hb.zero (by norm_num : (0:ℝ) ≤ 4))
      (mul_le_mul_of_nonneg_left (Terms.linear_size hb hs) (sq_nonneg _))
      (by positivity) (by norm_num)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left h₅ (sq_nonneg g)]
  simp only [varianceCurve,zero_mul,add_zero,neg_zero,Real.exp_zero,mul_one,mean_zero]
  change g^2 + (g^2)^2*p.B + 4*p.zero*(g^2*p.linear g) ≤ _
  linarith only [hx,he]

theorem full_size (hp : Prices φ ε t) (hQ : matrixCube Q (1/8))
    (ht : 0 < (ε*ℓ)^2) (hu : (ε*ℓ)^2 ≤ 1) (hs : Small t g ℓ)
    (hb : (contractions φ Q ε ℓ c).Bounds C t g ℓ d)
    (ha : |a| ≤ 2*C*(g*ℓ^2)^2) (hw : |w| ≤ g^2) :
    varianceSample W φ hQ ε ℓ c g a w 0 ≤ (t*(g*ℓ^2))^2 := by
  obtain ⟨_,hh⟩ := (full_control W hp hQ ht hu hs hb.room hb.mass ha hw).exists
  have hr : t^2*(g*ℓ^2)^5/2 ≤ g^2 := by
    have hg : g^2 ≤ 1 := by
      simpa only [pow_zero,mul_one,inv_one] using hs.shrink (by decide : 0+0 ≤ 30)
    have h₀ : (g^2)^2*(t^2)⁻¹ ≤ g^2 :=
      (mul_le_of_le_one_right (sq_nonneg _) (inv_le_one_of_one_le₀
        (one_le_pow₀ hs.unit))).trans (pow_le_of_le_one (sq_nonneg g) hg (by decide))
    linarith only [Terms.err_cov hs,h₀,sq_nonneg g]
  have hx := (le_abs_self _).trans (hh.right.trans hr)
  have hi : g ≤ g*ℓ^2 := le_mul_of_one_le_right hs.positive.le (one_le_pow₀ hs.lower)
  rw [mul_pow t]
  refine le_trans ?_ (mul_le_mul (by nlinarith only [hs.big] : 11 ≤ t^2)
    (pow_le_pow_left₀ hs.positive.le hi 2) (sq_nonneg _) (sq_nonneg _))
  linarith only [hx,corrected_size (a := a) (w := w) hs hb]

end Critical.Tangent.Origin
