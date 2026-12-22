import Critical.OriginBeamTriangle

noncomputable section
namespace Critical.Tangent.Origin
open PAM4D FixedMass MeasureTheory Modes TwoLoop.Return Trajectory.FirstContact.Outer
open scoped FixedMass
set_option maxHeartbeats 410000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
local notation "μ" => (P : Measure Ω)
variable {Q : KineticMatrix} {ε ℓ g t M c : ℝ}


theorem primary_error (hQ : matrixCube Q (1/8)) (hi : i.ε = ε)
    (hp : Prices φ ε t) (hs : Small t g ℓ) (hc : |(ε*ℓ)^2*(c-1)| ≤ t^5*g^2) :
    let Y := centeredField W φ hQ ε ℓ c g 0 0 0
    SquareBound μ (fun z => Y z - (primary φ W i g z:ℂ)) (g/2000) := by
  intro Y
  have he := hp.1
  have h₀ := zero_lt_one.trans_le hs.lower
  have ht : 0 < (ε*ℓ)^2 := by positivity
  have hg := hs.positive
  obtain ⟨hf,hu⟩ := Prices.cov i (φ := φ) (t := t) (hi.symm ▸ hp)
  have hy : Y = Trajectory.centeredRead P
      (diagValue φ W i hQ ((ε*ℓ)^2) g (g^2) c 0) := by
    have hh : i.ε = ε * Real.exp (-(0:ℝ)) := by simpa using hi
    unfold Y
    rw [centeredField,field,wave_eq W hQ (slide_eps hh)]
    simp only [wave,zero_mul,zero_div,add_zero,Real.sqrt_sq hg.le]
  have hiY : Integrable Y μ :=
    (field_int W hQ ht).sub (integrable_const _)
  have hY := (memLp_two_iff_integrable_sq_norm hiY.aestronglyMeasurable).mpr
    (centered_int W hQ ht)
  have hP := (memLp_two_iff_integrable_sq_norm
    (primary_int φ W i g).1.ofReal.aestronglyMeasurable).mpr (primary_corr φ W i g).int_sq
  refine ⟨by positivity,(memLp_two_iff_integrable_sq_norm
    (hY.sub hP).aestronglyMeasurable).mp (hY.sub hP),?_⟩
  rw [hy]
  refine (beam_limit φ W i ht hQ hf g c).trans (beam_size he hs
    (tsum_nonneg (covariance_nn _ _)) ?_ hc)
  rwa [← hi]

theorem Small.read_tiny (h : Small t g ℓ) :
    t*(g*ℓ^2)^4/16 ≤ g/2000 := by
  have ht := zero_lt_one.trans_le h.unit
  have hg := h.positive
  have hr := h.shrink (by decide : 17+4 ≤ 30)
  have hh : g ≤ 1 := by
    simpa only [pow_zero,mul_one,inv_one] using h.reduce (by decide : 0+0 ≤ 30)
  have ha : (t^4)⁻¹ ≤ 1/2000 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) ((by norm_num : (2000:ℝ) ≤ 16^4).trans
      (pow_le_pow_left₀ (by norm_num) h.big _))
  have hb := mul_le_mul_of_nonneg_left (hr.trans ha) hg.le
  have hc := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ g^3*t^17)
  have hd := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans h.lower) h.upper 8) (by positivity : 0 ≤ t*g^4)
  linarith only [hb,hc,hd,hg]

theorem primary_read {X : Ω → ℝ} (hQ : matrixCube Q (1/8)) (hi : i.ε = ε)
    (hp : Prices φ ε t) (hs : Small t g ℓ) (hc : |(ε*ℓ)^2*(c-1)| ≤ t^5*g^2)
    (hx : Integrable X μ)
    (he : SquareBound μ (fun z => (X z:ℂ) - centeredField W φ hQ ε ℓ c g 0 0 0 z)
      (t*(g*ℓ^2)^4/16)) :
    SquareBound μ (fun z => X z-primary φ W i g z) (g/1000) ∧ SquareBound μ X (2*g) := by
  have hh := primary_error W i hQ hi hp hs hc
  have hu := (primary_int φ W i g).1
  have hd : SquareBound μ (fun z => X z-primary φ W i g z) (g/1000) := by
    refine ((he.relax hs.read_tiny).plus hh (hu := hx.sub hu) ?_).relax
      (by linarith only)
    intro z
    rw [Pi.sub_apply,← Complex.norm_real,Complex.ofReal_sub]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hg := hs.positive
  have hP : SquareBound μ (primary φ W i g) g := by
    refine ⟨hg.le,?_,?_⟩ <;> simp only [Real.norm_eq_abs,sq_abs]
    · exact (primary_square φ W i g).1
    · exact (primary_square φ W i g).2.le
  refine ⟨hd,(hd.plus hP hx ?_).relax (by linarith only [hg])⟩
  intro z
  exact (le_of_eq (congrArg norm (sub_add_cancel (X z) (primary φ W i g z)).symm)).trans
    (norm_add_le _ _)

end Critical.Tangent.Origin

