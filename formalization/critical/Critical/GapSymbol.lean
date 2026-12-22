import Critical.ReadoutGap
import FixedMass.ScreeningGap

/-!
# Anisotropic drift and detection of low energy in the gap argument

Time is the square of the radius. The Fourier screening symbol is
anisotropic, while the observing heat operator uses the Euclidean
massive frequency. Only the lower ellipticity bound is used.
-/
noncomputable section
namespace Critical.Screen
open PAM4D FixedMass
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 600000

variable (a : RealAxis.HeatSymbol) {s t σ δ : ℝ}

def corr (t : ℝ) := a.L (-Real.log (Real.sqrt t))

theorem corr_radius {r : ℝ} (hr : 0 < r) : corr a (r^2) = a.L (-Real.log r) := by
  rw [corr,Real.sqrt_sq hr.le]

theorem corr_repr (ht : 0 < t) (u : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (corr a t u) k =
      (correctionSymbol t (a.ω k) : ℂ) * (torusOperatorFourierBasis 1).repr u k := by
  rw [corr,RealAxis.HeatSymbol.L,torusFourierMultiplier_repr]
  simp only [RealAxis.HeatSymbol.time,neg_neg,Real.exp_log (Real.sqrt_pos.mpr ht),Real.sq_sqrt ht.le]

theorem corr_real (t : ℝ) (u : UnitTorusL2) : (⟪corr a t u,u⟫_ℂ).im = 0 :=
  Readout.reference_real a _ u

private theorem diagonal_sum {u v : UnitTorusL2} {b : Grid 4 → ℝ}
    (hv : ∀ k, (torusOperatorFourierBasis 1).repr v k =
      (b k : ℂ) * (torusOperatorFourierBasis 1).repr u k) :
    HasSum (fun k : Grid 4 => b k * ‖(torusOperatorFourierBasis 1).repr u k‖^2)
      (⟪v,u⟫_ℂ).re := by
  let e := (torusOperatorFourierBasis 1).repr
  have hh : HasSum (fun k : Grid 4 => ⟪e v k,e u k⟫_ℂ)
      ⟪e v,e u⟫_ℂ := lp.hasSum_inner _ _
  rw [← e.inner_map_map v u]
  apply (hh.mapL Complex.reCLM).congr_fun
  intro k
  change _ = (⟪e v k,e u k⟫_ℂ).re
  rw [show e v k = (b k : ℂ) • e u k from hv k,inner_smul_left,Complex.conj_ofReal,
    Complex.re_ofReal_mul]
  exact congrArg (_ * ·) (norm_sq_eq_re_inner (𝕜 := ℂ) (e u k))

theorem corr_sum (ht : 0 < t) (u : UnitTorusL2) :
    HasSum (fun k : Grid 4 => correctionSymbol t (a.ω k) *
        ‖(torusOperatorFourierBasis 1).repr u k‖^2)
      (⟪corr a t u,u⟫_ℂ).re :=
  diagonal_sum (corr_repr a ht u)

theorem corr_pos (ht : 0 < t) (u : UnitTorusL2) :
    0 ≤ (⟪corr a t u,u⟫_ℂ).re := by
  refine hasSum_le (fun k => ?_) hasSum_zero (corr_sum a ht u)
  exact mul_nonneg (correctionSymbol_pos ht (a.pos k)).le (sq_nonneg _)

/-- The isotropic derivative bound applies to each reference frequency. -/
theorem corr_norm_sub_le (hs : 0 < s) (hst : s ≤ t) :
    ‖corr a s - corr a t‖ ≤ (4/s^2)*(t-s) := by
  let b (k : Grid 4) : ℂ := ↑(correctionSymbol s (a.ω k) - correctionSymbol t (a.ω k))
  have hc : 0 ≤ (4/s^2)*(t-s) := mul_nonneg (by positivity) (sub_nonneg.mpr hst)
  have hb (k) : ‖b k‖ ≤ (4/s^2)*(t-s) := by
    have hu := correctionSymbol_norm_sub_le (a.pos k) hs le_rfl hst
    rw [Real.norm_eq_abs (s-t),abs_of_nonpos (sub_nonpos.mpr hst),neg_sub] at hu
    simpa only [b,Complex.norm_real] using hu
  have he : corr a s - corr a t = torusFourierMultiplier b hc hb := by
    ext u : 1
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    simp only [ContinuousLinearMap.sub_apply,map_sub,lp.coeFn_sub,Pi.sub_apply,
      torusFourierMultiplier_repr,corr_repr a hs,corr_repr a (hs.trans_le hst),b,
      Complex.ofReal_sub,sub_mul]
  rw [he]
  exact torusFourierMultiplier_norm_le _ _ _

theorem corr_drop (hs : 0 < s) (hst : s ≤ t) (u : UnitTorusL2) :
    (⟪corr a s u,u⟫_ℂ).re - (4/s^2)*(t-s)*‖u‖^2 ≤ (⟪corr a t u,u⟫_ℂ).re := by
  let T := corr a s - corr a t
  have hu : ‖T u‖ ≤ (4/s^2)*(t-s)*‖u‖ :=
    (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right (corr_norm_sub_le a hs hst) (norm_nonneg _))
  have hh := (re_inner_le_norm (𝕜 := ℂ) (T u) u).trans
    (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
  change (⟪T u,u⟫_ℂ).re ≤ _ at hh
  rw [show T u = corr a s u - corr a t u by rfl,inner_sub_left,Complex.sub_re] at hh
  linarith only [hh]

theorem see_low_symbol {x y : ℝ} (hx : 0 < x) (hy : y ≤ 2*x)
    (hs : 0 < s) (hδ : 0 < δ) (hσ : 0 < σ) (hσ' : 128*σ ≤ δ*s) :
    s*correctionSymbol s x ≤ δ/4 + 2*freeHeatSymbol σ y^2 := by
  have hu := mul_pos hs hx
  by_cases he : 16 ≤ δ*(s*x)
  · have hh := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (s*x/2)) 2
    rw [sq (Real.exp _),← Real.exp_add,add_halves] at hh
    have hg : (s*x)^2/4 ≤ Real.exp (s*x) - 1 := by linarith only [hh,hu]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [correctionSymbol,← mul_div_assoc,div_le_iff₀
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr hu))]
    linarith only [mul_le_mul_of_nonneg_left he hu.le,mul_le_mul_of_nonneg_left hg hδ.le]
  · have h₁ : s*correctionSymbol s x ≤ 1 :=
      (mul_le_mul_of_nonneg_left (correctionSymbol_le_inv_time hs hx) hs.le).trans_eq
        (mul_inv_cancel₀ hs.ne')
    have hl : 2*σ*y ≤ 1/2 := by
      linarith only [he,mul_le_mul_of_nonneg_left hy hσ.le,mul_le_mul_of_nonneg_right hσ' hx.le]
    refine h₁.trans (le_add_of_nonneg_of_le (by positivity) ?_)
    rw [freeHeatSymbol,sq,← Real.exp_add]
    linarith only [hl,Real.add_one_le_exp (-σ*y + -σ*y)]

private theorem parseval (u : UnitTorusL2) :
    HasSum (fun k : Grid 4 => ‖(torusOperatorFourierBasis 1).repr u k‖^2) (‖u‖^2) := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,LinearIsometryEquiv.norm_map] using
    lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) ((torusOperatorFourierBasis 1).repr u)

/-- In (T:seelow) a large earlier correction forces mass in the
isotropic heat probe at the finer averaging scale. -/
theorem see_low (hs : 0 < s) (hδ : 0 < δ) (hσ : 0 < σ) (hσ' : 128*σ ≤ δ*s)
    (u : UnitTorusL2) :
    s*(⟪corr a s u,u⟫_ℂ).re ≤ δ/4*‖u‖^2 + 2*‖massiveHeat 1 σ hσ u‖^2 := by
  refine hasSum_le (fun k => ?_) ((corr_sum a hs u).mul_left s)
    (((parseval u).mul_left (δ/4)).add ((parseval (massiveHeat 1 σ hσ u)).mul_left 2))
  have hh := see_low_symbol (a.pos k) (a.lower k) hs hδ hσ hσ'
  simp only [massiveHeat_repr,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (freeHeatSymbol_pos _ _).le,mul_pow,← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right hh (sq_nonneg _)

/-- Below the starting radius there is no earlier gap. The massive
Dirichlet form instead bounds the heat loss at time σ. -/
theorem heat_lower (hσ : 0 < σ) (u : UnitTorusDomain) :
    ‖(u : UnitTorusL2)‖^2 - 2*σ*(⟪bareDomainOperator 1 u,(u : UnitTorusL2)⟫_ℂ).re ≤
      ‖massiveHeat 1 σ hσ u‖^2 := by
  have hh := diagonal_sum (bareDomainOperator_repr 1 u)
  refine hasSum_le (fun k => ?_) ((parseval u).sub (hh.mul_left (2*σ)))
    (parseval (massiveHeat 1 σ hσ u))
  have hk : 1 - 2*σ*massiveFrequency 1 k ≤ freeHeatSymbol σ (massiveFrequency 1 k)^2 := by
    rw [freeHeatSymbol,sq,← Real.exp_add]
    linarith only [Real.add_one_le_exp (-σ*massiveFrequency 1 k + -σ*massiveFrequency 1 k)]
  simp only [massiveHeat_repr,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (freeHeatSymbol_pos _ _).le,mul_pow,← mul_assoc]
  simpa only [sub_mul,one_mul] using mul_le_mul_of_nonneg_right hk
    (sq_nonneg ‖(torusOperatorFourierBasis 1).repr (u : UnitTorusL2) k‖)

/-- The initial potential bound and a low local energy suffice for
the microscopic branch of (T:seelow). Here q is the initial energy. -/
theorem heat_micro {q L : ℝ} (hσ : 0 < σ) (u : UnitTorusDomain)
    (h₀ : 1/2*(⟪bareDomainOperator 1 u,(u : UnitTorusL2)⟫_ℂ).re - L*‖(u : UnitTorusL2)‖^2 ≤ q)
    (h₁ : q ≤ 5*δ/t * ‖(u : UnitTorusL2)‖^2) (h₂ : 8*σ*(5*δ/t+L) ≤ 1) :
    ‖(u : UnitTorusL2)‖^2/4 ≤ ‖massiveHeat 1 σ hσ u‖^2 := by
  apply le_trans _ (heat_lower hσ u)
  linarith only [mul_le_mul_of_nonneg_left (h₀.trans h₁) hσ.le,
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg ‖(u : UnitTorusL2)‖),
    sq_nonneg ‖(u : UnitTorusL2)‖]


end Critical.Screen

