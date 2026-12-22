import Critical.OriginBeamRead
import Critical.OriginBeamSize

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


theorem beam_fifth (he : 0 < ε) (hs : Small t g ℓ) (hu : 0 ≤ M) (hm : M ≤ (ε⁻¹)^4*t)
    (hc : |(ε*ℓ)^2*(c-1)| ≤ t^5*g^2) :
    beamWick (g^2) ((ε*ℓ)^2) c M ≤ (g/2000/t^5)^2 := by
  let d := (t^20)⁻¹
  let r := (ε*ℓ)^2
  have ht := zero_lt_one.trans_le hs.unit
  have hp := zero_lt_one.trans_le hs.lower
  have hx : r^2*M ≤ t^9 := by
    refine (mul_le_mul_of_nonneg_left hm (sq_nonneg _)).trans ?_
    have heq : r^2*((ε⁻¹)^4*t) = ℓ^4*t := by unfold r; field_simp; ring
    exact heq.trans_le ((mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hp.le hs.upper 4) ht.le).trans_eq (by ring))
  have hy : g^2*(r^2*M) ≤ d :=
    (mul_le_mul_of_nonneg_left hx (sq_nonneg _)).trans (hs.shrink (by decide))
  have hz : |r*(c-1)| ≤ d :=
    hc.trans ((mul_comm _ _).trans_le (hs.shrink (by decide)))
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
  have hd : d^2 ≤ d := by
    have hu : d ≤ 1 := by
      unfold d
      rw [inv_eq_one_div]
      exact div_le_self zero_le_one (one_le_pow₀ hs.unit)
    nlinarith only [hu,show 0 ≤ d by unfold d; positivity]
  have h₀ : 160000000 ≤ t^10 := (by norm_num : (160000000:ℝ) ≤ 16^10).trans
    (pow_le_pow_left₀ (by norm_num) hs.big _)
  have he : 40*d ≤ 1/2000^2/(t^5)^2 := by
    unfold d
    rw [← div_eq_mul_inv,← pow_mul,show 5*2=10 by decide,show t^20=t^10*t^10 by ring]
    refine le_trans (le_of_eq (by ring : 40/(t^10*t^10) = 40/t^10/t^10)) ?_
    exact div_le_div_of_nonneg_right
      ((div_le_div_iff₀ (by positivity : 0 < t^10) (by norm_num : (0:ℝ) < 2000^2)).mpr
        (by linarith only [h₀])) (by positivity)
  refine (mul_le_mul_of_nonneg_left (le_trans (by linarith only [hd]) he)
    (sq_nonneg g)).trans_eq ?_
  ring

theorem primary_fifth_error (hQ : matrixCube Q (1/8)) (hi : i.ε = ε)
    (hp : Prices φ ε t) (hs : Small t g ℓ) (hc : |(ε*ℓ)^2*(c-1)| ≤ t^5*g^2) :
    let Y := centeredField W φ hQ ε ℓ c g 0 0 0
    SquareBound μ (fun z => Y z - (primary φ W i g z:ℂ)) (g/2000/t^5) := by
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
  have htp := zero_lt_one.trans_le hs.unit
  have hiY : Integrable Y μ :=
    (field_int W hQ ht).sub (integrable_const _)
  have hY := (memLp_two_iff_integrable_sq_norm hiY.aestronglyMeasurable).mpr
    (centered_int W hQ ht)
  have hP := (memLp_two_iff_integrable_sq_norm
    (primary_int φ W i g).1.ofReal.aestronglyMeasurable).mpr (primary_corr φ W i g).int_sq
  refine ⟨by positivity,(memLp_two_iff_integrable_sq_norm
    (hY.sub hP).aestronglyMeasurable).mp (hY.sub hP),?_⟩
  rw [hy]
  refine (beam_limit φ W i ht hQ hf g c).trans (beam_fifth he hs
    (tsum_nonneg (covariance_nn _ _)) ?_ hc)
  rwa [← hi]

theorem Small.read_fifth (h : Small t g ℓ) :
    t*(g*ℓ^2)^4/16 ≤ g/2000/t^5 := by
  have ht := zero_lt_one.trans_le h.unit
  have hg := h.positive
  have hr := h.shrink (by decide : 22+4 ≤ 30)
  have hh : g ≤ 1 := by
    simpa only [pow_zero,mul_one,inv_one] using h.reduce (by decide : 0+0 ≤ 30)
  have ha : (t^4)⁻¹ ≤ 1/2000 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) ((by norm_num : (2000:ℝ) ≤ 16^4).trans
      (pow_le_pow_left₀ (by norm_num) h.big _))
  have hb := mul_le_mul_of_nonneg_left (hr.trans ha) hg.le
  have hc := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ g^3*t^22)
  have hd := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans h.lower) h.upper 8) (by positivity : 0 ≤ t^6*g^4)
  rw [le_div_iff₀ (by positivity : 0 < t^5)]
  linarith only [hb,hc,hd,hg]

theorem primary_fifth {X : Ω → ℝ} (hQ : matrixCube Q (1/8)) (hi : i.ε = ε)
    (hp : Prices φ ε t) (hs : Small t g ℓ) (hc : |(ε*ℓ)^2*(c-1)| ≤ t^5*g^2)
    (hx : Integrable X μ)
    (he : SquareBound μ (fun z => (X z:ℂ) - centeredField W φ hQ ε ℓ c g 0 0 0 z)
      (t*(g*ℓ^2)^4/16)) :
    SquareBound μ (fun z => X z-primary φ W i g z) (g/1000/t^5) := by
  have hh := primary_fifth_error W i hQ hi hp hs hc
  have hu := (primary_int φ W i g).1
  have hd : SquareBound μ (fun z => X z-primary φ W i g z) (g/1000/t^5) := by
    refine ((he.relax hs.read_fifth).plus hh (hu := hx.sub hu) ?_).relax
      (le_of_eq (by ring))
    intro z
    rw [Pi.sub_apply,← Complex.norm_real,Complex.ofReal_sub]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  exact hd

end Critical.Tangent.Origin
