import Critical.OriginBeamRead

/-! A vanishing relative L² error for the centered zero mode. -/
noncomputable section
namespace Critical.Tangent.Origin
open PAM4D FixedMass MeasureTheory Modes TwoLoop.Return Trajectory.FirstContact.Outer
open scoped FixedMass
set_option maxHeartbeats 980000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
local notation "μ" => (P : Measure Ω)
variable {Q : KineticMatrix} {ε ℓ g t M c : ℝ}


theorem Small.tiny_at (h : Small t g ℓ) {δ : ℝ} (hd : 0 < δ) (_hu' : δ ≤ 1) (ht' : 100/δ^2 ≤ t) {n : ℕ} (hn : n ≤ 18) :
    g^2*t^n ≤ δ^2/100 := by
  refine (h.shrink (by omega : n+1 ≤ 30)).trans ?_
  rw [pow_one,inv_eq_one_div,div_le_div_iff₀ (zero_lt_one.trans_le h.unit) (by norm_num)]
  linarith only [(div_le_iff₀ (sq_pos_of_pos hd)).mp ht']

theorem beam_size_at {δ : ℝ} (hd : 0 < δ) (hu' : δ ≤ 1) (ht' : 100/δ^2 ≤ t) (he : 0 < ε) (hs : Small t g ℓ) (hu : 0 ≤ M) (hm : M ≤ (ε⁻¹)^4*t)
    (hc : |(ε*ℓ)^2*(c-1)| ≤ t^5*g^2) :
    beamWick (g^2) ((ε*ℓ)^2) c M ≤ (δ*g)^2 := by
  let d := δ^2/100
  let r := (ε*ℓ)^2
  have ht := zero_lt_one.trans_le hs.unit
  have hp := zero_lt_one.trans_le hs.lower
  have hx : r^2*M ≤ t^9 := by
    refine (mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans ?_
    have heq : r^2*((ε⁻¹)^4*t) = ℓ^4*t := by unfold r; field_simp; ring
    exact heq.trans_le ((mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hp.le hs.upper 4) ht.le).trans_eq (by ring))
  have hy : g^2*(r^2*M) ≤ d :=
    (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans (hs.tiny_at hd hu' ht' (by decide))
  have hz : |r*(c-1)| ≤ d :=
    hc.trans ((mul_comm _ _).trans_le (hs.tiny_at hd hu' ht' (by decide)))
  have hh : (r*(c-1))^2 ≤ d^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hz 2
  have ha := pow_le_pow_left₀ (by positivity) hy 2
  unfold beamWick
  rw [show (ε*ℓ)^2 = r from rfl,show g^2*(2*(g^2)^2*(15*r^4*M^2)+2*(4*(r*(c-1))^2)) +
    (g^2)^2*(2*r^2*M) = g^2*(30*(g^2*(r^2*M))^2+8*(r*(c-1))^2+2*(g^2*(r^2*M))) by ring]
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 30))
    (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 8)))
    (mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℝ) ≤ 2))) (sq_nonneg g)).trans ?_
  have hl : d^2 ≤ d := by
    have hu : d ≤ 1 := by unfold d; nlinarith
    rw [sq]
    exact mul_le_of_le_one_right (by unfold d; positivity) hu
  rw [mul_pow,mul_comm (δ^2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  unfold d at *
  linarith only [hl,sq_nonneg δ]

theorem primary_error_at {δ : ℝ} (hd : 0 < δ) (hu' : δ ≤ 1) (ht' : 100/δ^2 ≤ t) (hQ : matrixCube Q (1/8)) (hi : i.ε = ε)
    (hp : Prices φ ε t) (hs : Small t g ℓ) (hc : |(ε*ℓ)^2*(c-1)| ≤ t^5*g^2) :
    let Y := centeredField W φ hQ ε ℓ c g 0 0 0
    SquareBound μ (fun z => Y z - (primary φ W i g z:ℂ)) (δ*g) := by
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
  refine (beam_limit φ W i ht hQ hf g c).trans (beam_size_at hd hu' ht' he hs
    (tsum_nonneg (covariance_nn _ _)) ?_ hc)
  rwa [← hi]

theorem Small.read_tiny_at {δ : ℝ} (hd : 0 < δ) (hu' : δ ≤ 1) (ht' : 100/δ^2 ≤ t) (h : Small t g ℓ) :
    t*(g*ℓ^2)^4/16 ≤ δ*g := by
  have ht := zero_lt_one.trans_le h.unit
  have hg := h.positive
  have hr := h.shrink (by decide : 17+4 ≤ 30)
  have hh : g ≤ 1 := by
    simpa only [pow_zero,mul_one,inv_one] using h.reduce (by decide : 0+0 ≤ 30)
  have ha : (t^4)⁻¹ ≤ δ := by
    rw [inv_eq_one_div]
    refine (one_div_le_one_div_of_le ht (le_self_pow₀ h.unit (by decide : (4:ℕ) ≠ 0))).trans ?_
    rw [div_le_iff₀ ht]
    have hh := (div_le_iff₀ (sq_pos_of_pos hd)).mp ht'
    linarith only [hh,mul_le_mul_of_nonneg_left
      (show δ^2 ≤ δ by nlinarith) ht.le]
  have hb := mul_le_mul_of_nonneg_left (hr.trans ha) hg.le
  have hc := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ g^3*t^17)
  have hd := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans h.lower) h.upper 8) (by positivity : 0 ≤ t*g^4)
  linarith only [hb,hc,hd,hg,mul_nonneg hg.le (show 0 ≤ δ by positivity)]

theorem primary_read_at {δ : ℝ} (hd : 0 < δ) (hu' : δ ≤ 1) (ht' : 100/δ^2 ≤ t) {X : Ω → ℝ} (hQ : matrixCube Q (1/8)) (hi : i.ε = ε)
    (hp : Prices φ ε t) (hs : Small t g ℓ) (hc : |(ε*ℓ)^2*(c-1)| ≤ t^5*g^2)
    (hx : Integrable X μ)
    (he : SquareBound μ (fun z => (X z:ℂ) - centeredField W φ hQ ε ℓ c g 0 0 0 z)
      (t*(g*ℓ^2)^4/16)) :
    SquareBound μ (fun z => X z-primary φ W i g z) (2*δ*g) := by
  have hh := primary_error_at W i hd hu' ht' hQ hi hp hs hc
  have hu := (primary_int φ W i g).1
  refine ((he.relax (hs.read_tiny_at hd hu' ht')).plus hh (hu := hx.sub hu) ?_).relax
    (by linarith only)
  intro z
  rw [Pi.sub_apply,← Complex.norm_real,Complex.ofReal_sub]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

end Critical.Tangent.Origin
