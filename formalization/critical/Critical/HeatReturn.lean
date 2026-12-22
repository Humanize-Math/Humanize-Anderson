import Critical.HeatExterior

/-!
# Anisotropic heat multipliers at the return to the real axis

For the reference energy ω(k) let K be the short Green operator, Q the
square root of the heat operator, and L the screening correction.
The bounded multiplier F represents K⁻¹Q. The effective Hamiltonian is
D − F(R−K)F, where R is the screened inverse. All identities are on the
same Fourier domain, including the inverse identity for this Hamiltonian.
-/

noncomputable section
namespace Critical.RealAxis
open PAM4D FixedMass
open scoped ENNReal InnerProductSpace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 600000

private theorem as_multiplier {A : Op} {a : Grid 4 → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (ha : ∀ k, ‖a k‖ ≤ C)
    (h : ∀ k, A (torusOperatorMode 1 k) = a k • torusOperatorMode 1 k) :
    A = torusFourierMultiplier a hC ha := by
  let E := torusOperatorFourierBasis 1
  let B : Op := torusFourierMultiplier a hC ha
  have he (k : Grid 4) : A (E k) = B (E k) := by
    rw [show E k = torusOperatorMode 1 k from torusOperatorFourierBasis_apply _, h]
    apply E.repr.injective
    ext l
    unfold E B
    rw [torusFourierMultiplier_repr,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
    by_cases hl : l = k
    · rw [hl]
    · rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
        (torusOperatorMode_orthonormal 1).inner_eq_zero hl,mul_zero,mul_zero]
  ext f : 1
  apply HasSum.unique ((E.hasSum_repr f).mapL A)
  apply HasSum.congr_fun ((E.hasSum_repr f).mapL B)
  intro k
  simp only [Function.comp_apply,map_smul,he]

/-- Comparison with the Euclidean Fourier energy on the reference cube.
The upper bound keeps the zeroth order term at exactly one. -/
structure HeatSymbol where
  ω : Grid 4 → ℝ
  lower : ∀ k, massiveFrequency 1 k ≤ 2 * ω k
  upper : ∀ k, ω k ≤ 1 + 2 * frequency k

namespace HeatSymbol

def time (s : ℝ) : ℝ := Real.exp (-s)^2

theorem time_pos (s : ℝ) : 0 < time s := sq_pos_of_pos (Real.exp_pos _)

variable (d : HeatSymbol) (s : ℝ)

theorem pos (k : Grid 4) : 0 < d.ω k := by
  linarith only [d.lower k, massiveFrequency_pos zero_lt_one k]

private theorem ratio_bound (k : Grid 4) :
    ‖((d.ω k / massiveFrequency 1 k : ℝ) : ℂ)‖ ≤ 2 := by
  have hf := massiveFrequency_pos zero_lt_one k
  rw [Complex.norm_real,Real.norm_of_nonneg (div_nonneg (d.pos _).le hf.le),
    div_le_iff₀ hf]
  have h : massiveFrequency 1 k = 1 + frequency k := rfl
  linarith only [h,d.upper k]

/-- Reference operator with the usual second order Fourier domain. -/
def D : Hamiltonian :=
  (torusFourierMultiplier (L := 1) _ (by norm_num : (0:ℝ) ≤ 2)
    d.ratio_bound).toLinearMap.comp (bareDomainOperator 1)

theorem D_repr (u : UnitTorusDomain) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (d.D u) k =
      (d.ω k : ℂ) * (torusOperatorFourierBasis 1).repr (u : UnitTorusL2) k := by
  unfold D
  rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, torusFourierMultiplier_repr,
    bareDomainOperator_repr, ← mul_assoc, ← Complex.ofReal_mul,
    div_mul_cancel₀ _ (massiveFrequency_pos zero_lt_one k).ne']

private theorem correct_bound (k : Grid 4) :
    ‖(correctionSymbol (time s) (d.ω k) : ℂ)‖ ≤ (time s)⁻¹ := by
  rw [Complex.norm_real,Real.norm_of_nonneg (correctionSymbol_pos (time_pos _) (d.pos _)).le]
  exact correctionSymbol_le_inv_time (time_pos _) (d.pos _)

def L : Op := torusFourierMultiplier _ (inv_nonneg.mpr (time_pos _).le) (d.correct_bound s)

def screened (A : Hamiltonian) : Hamiltonian :=
  A + (d.L s).toLinearMap.comp UnitTorusDomain.subtype

theorem screened_apply (A : Hamiltonian) (u : UnitTorusDomain) :
    d.screened s A u = A u + d.L s (u : UnitTorusL2) := rfl

theorem regularized_repr (u : UnitTorusDomain) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (d.screened s d.D u) k =
      ((d.ω k + correctionSymbol (time s) (d.ω k) : ℝ) : ℂ) *
        (torusOperatorFourierBasis 1).repr (u : UnitTorusL2) k := by
  rw [screened_apply,map_add,lp.coeFn_add,Pi.add_apply,D_repr,L,
    torusFourierMultiplier_repr,Complex.ofReal_add,add_mul]

def bridge (k : Grid 4) :=
  freeHeatSymbol (time s/2) (d.ω k) / cutoffGreenSymbol (time s) (d.ω k)

private theorem bridge_bound (k : Grid 4) :
    ‖(d.bridge s k : ℂ)‖ ≤ (time s/2)⁻¹ := by
  have hs := time_pos s
  have hx := d.pos k
  have hp := cutoffGreenSymbol_pos hs hx
  have hq := cutoffGreenSymbol_pos (half_pos hs) hx
  have hle : cutoffGreenSymbol (time s/2) (d.ω k) ≤ cutoffGreenSymbol (time s) (d.ω k) := by
    unfold cutoffGreenSymbol
    apply div_le_div_of_nonneg_right _ hx.le
    apply sub_le_sub_left
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hx.le)
  unfold bridge
  rw [Complex.norm_real,Real.norm_of_nonneg (div_nonneg (freeHeatSymbol_pos _ _).le hp.le)]
  calc
    _ ≤ freeHeatSymbol (time s/2) (d.ω k) / cutoffGreenSymbol (time s/2) (d.ω k) :=
      div_le_div_of_nonneg_left (freeHeatSymbol_pos _ _).le hq hle
    _ = correctionSymbol (time s/2) (d.ω k) := by
      rw [div_eq_iff hq.ne',mul_comm,cutoffGreenSymbol_mul_correctionSymbol (half_pos hs) hx]
    _ ≤ _ := correctionSymbol_le_inv_time (half_pos hs) hx

def F : Op := torusFourierMultiplier _ (inv_nonneg.mpr (half_pos (time_pos _)).le)
  (d.bridge_bound s)

theorem bridge_mul (k : Grid 4) : d.bridge s k * freeHeatSymbol (time s/2) (d.ω k) =
    correctionSymbol (time s) (d.ω k) := by
  have hs := time_pos s
  have hx := d.pos k
  apply mul_left_cancel₀ (cutoffGreenSymbol_pos hs hx).ne'
  rw [← mul_assoc,bridge,mul_div_cancel₀ _ (cutoffGreenSymbol_pos hs hx).ne',
    cutoffGreenSymbol_mul_correctionSymbol hs hx]
  unfold freeHeatSymbol
  rw [← Real.exp_add]
  congr 1
  ring

private theorem lifted_bound (k : Grid 4) :
    ‖((massiveFrequency 1 k * cutoffGreenSymbol (time s) (d.ω k) : ℝ) : ℂ)‖ ≤ 2 := by
  have h := cutoffGreenSymbol_pos (time_pos s) (d.pos k)
  rw [Complex.norm_real,Real.norm_of_nonneg
    (mul_nonneg (massiveFrequency_pos zero_lt_one k).le h.le)]
  refine (mul_le_mul_of_nonneg_right (d.lower k) h.le).trans ?_
  rw [mul_assoc, mul_comm (d.ω k), cutoffGreenSymbol_mul_mass (d.pos k)]
  linarith only [freeHeatSymbol_pos (time s) (d.ω k)]

private theorem short_bound (k : Grid 4) :
    ‖(cutoffGreenSymbol (time s) (d.ω k) : ℂ)‖ ≤ time s := by
  rw [Complex.norm_real,Real.norm_of_nonneg (cutoffGreenSymbol_pos (time_pos _) (d.pos _)).le]
  exact cutoffGreenSymbol_le_time (d.pos _)

private theorem heat_bound (k : Grid 4) :
    ‖(freeHeatSymbol (time s / 2) (d.ω k) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_of_nonneg (freeHeatSymbol_pos _ _).le]
  exact freeHeatSymbol_le_one (half_pos (time_pos _)).le (d.pos _).le

end HeatSymbol
open HeatSymbol

/-- Single-mode identities suffice. The bridge formula is the effective
potential definition with both exterior factors already applied. -/
structure HeatData (z : Sample) (s : ℝ) where
  d : HeatSymbol
  short_mode : ∀ k, z.W (torusOperatorMode 1 k) =
    (cutoffGreenSymbol (time s) (d.ω k) : ℂ) • torusOperatorMode 1 k
  heat_mode : ∀ k, z.P (torusOperatorMode 1 k) =
    (freeHeatSymbol (time s/2) (d.ω k) : ℂ) • torusOperatorMode 1 k
  R : Op
  screen : IsDomainInverse (d.screened s z.B) R
  effective : ∀ f : UnitTorusDomain, z.H f =
    d.D f - d.F s ((R - z.W) (d.F s (f : UnitTorusL2)))

namespace HeatData
variable {z : Sample} {s : ℝ} (h : HeatData z s)

private theorem W_eq : z.W = torusFourierMultiplier _ (time_pos s).le (h.d.short_bound s) :=
  as_multiplier _ _ h.short_mode

private theorem P_eq : z.P = torusFourierMultiplier _ zero_le_one (h.d.heat_bound s) :=
  as_multiplier _ _ h.heat_mode

theorem W_repr (f : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (z.W f) k =
      (cutoffGreenSymbol (time s) (h.d.ω k) : ℂ) * (torusOperatorFourierBasis 1).repr f k := by
  rw [h.W_eq,torusFourierMultiplier_repr]

theorem P_repr (f : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (z.P f) k =
      (freeHeatSymbol (time s/2) (h.d.ω k) : ℂ) * (torusOperatorFourierBasis 1).repr f k := by
  rw [h.P_eq,torusFourierMultiplier_repr]

include h in
theorem short : ‖z.W‖ ≤ Real.exp (-s)^2 := by
  rw [h.W_eq]
  exact torusFourierMultiplier_norm_le _ _ _

include h in
theorem contract : ‖z.P‖ ≤ 1 := by
  rw [h.P_eq]
  exact torusFourierMultiplier_norm_le _ _ _

include h in
theorem symbol :
    ∃ b : Mode → ℝ, (∀ k, 0 ≤ b k ∧ b k ≤ Real.exp (-s)^2 * energy k) ∧
      ∀ R : Op, ∀ k : Mode, torusOperatorKernelCoeff (z.P * R * z.P) k.1 k.2 =
        (Real.exp (-b k) : ℂ) * torusOperatorKernelCoeff R k.1 k.2 := by
  let b (k : Mode) := time s / 2 * (h.d.ω k.1 + h.d.ω k.2)
  refine ⟨b,fun k => ?_,fun R k => ?_⟩
  · have hb : h.d.ω k.1 + h.d.ω k.2 ≤ 2 * energy k := by
      unfold energy
      linarith only [h.d.upper k.1,h.d.upper k.2]
    refine ⟨mul_nonneg (half_pos (time_pos _)).le (add_pos (h.d.pos _) (h.d.pos _)).le,?_⟩
    exact (mul_le_mul_of_nonneg_left hb (half_pos (time_pos s)).le).trans_eq
      (by unfold time; ring)
  · have he := h.P_repr (R (torusOperatorMode 1 k.2)) k.1
    rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,
      torusOperatorFourierBasis_apply] at he
    change ⟪torusOperatorMode 1 k.1,z.P (R (z.P (torusOperatorMode 1 k.2)))⟫_ℂ = _
    rw [h.heat_mode,map_smul,map_smul,inner_smul_right,he,torusOperatorKernelCoeff,
      ← mul_assoc,← Complex.ofReal_mul,freeHeatSymbol,freeHeatSymbol,← Real.exp_add]
    unfold b
    congr 3
    ring

include h in
private theorem domain (f : UnitTorusL2) : z.W f ∈ UnitTorusDomain := by
  let V : Op := torusFourierMultiplier _ (by norm_num : (0:ℝ) ≤ 2) (h.d.lifted_bound s)
  let G := bareGreen 1 zero_lt_one
  have hg := bareGreen_isDomainInverse 1 zero_lt_one
  have he : z.W f = G (V f) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    have hc := bareDomainOperator_repr 1 ⟨G (V f),hg.inDomain _⟩ k
    rw [hg.apply_inverse] at hc
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (massiveFrequency_pos zero_lt_one k).ne')
    refine Eq.trans ?_ hc
    unfold V
    rw [h.W_repr,torusFourierMultiplier_repr,Complex.ofReal_mul,mul_assoc]
  rw [he]
  exact hg.inDomain _

theorem inverse : IsDomainInverse (h.d.screened s h.d.D) z.W := by
  refine ⟨h.domain,?_,?_⟩
  · intro f
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [regularized_repr]
    change _ * (torusOperatorFourierBasis 1).repr (z.W f) k = _
    rw [h.W_repr,← mul_assoc,mul_comm _ (cutoffGreenSymbol _ _ : ℂ),
      ← Complex.ofReal_mul,cutoffGreenSymbol_mul_regularized (time_pos s) (h.d.pos k),
      Complex.ofReal_one,one_mul]
  · intro f
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [h.W_repr,regularized_repr,← mul_assoc,← Complex.ofReal_mul,
      cutoffGreenSymbol_mul_regularized (time_pos s) (h.d.pos k),Complex.ofReal_one,one_mul]

private theorem WF (f : UnitTorusL2) : z.W (h.d.F s f) = z.P f := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [h.W_repr,F,torusFourierMultiplier_repr,h.P_repr,← mul_assoc,← Complex.ofReal_mul,
    bridge,mul_div_cancel₀ _ (cutoffGreenSymbol_pos (time_pos _) (h.d.pos _)).ne']

private theorem FW (f : UnitTorusL2) : h.d.F s (z.W f) = z.P f := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [F,torusFourierMultiplier_repr,h.W_repr,h.P_repr,← mul_assoc,← Complex.ofReal_mul,
    bridge,div_mul_cancel₀ _ (cutoffGreenSymbol_pos (time_pos _) (h.d.pos _)).ne']

private theorem FP (f : UnitTorusL2) : h.d.F s (z.P f) = h.d.L s f := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [F,torusFourierMultiplier_repr,h.P_repr,L,torusFourierMultiplier_repr,← mul_assoc,
    ← Complex.ofReal_mul,bridge_mul]

include h in
theorem heat (R : Op) (hR : IsDomainInverse z.B R) :
    IsDomainInverse z.H (z.W + z.P * R * z.P) := by
  apply inverse_heat h.inverse h.screen hR (h.d.screened_apply s z.B) _ h.WF h.FW h.FP
  intro u
  rw [h.effective,ContinuousLinearMap.sub_apply,map_sub,h.WF,h.FP,screened_apply]
  abel

end HeatData


end Critical.RealAxis
