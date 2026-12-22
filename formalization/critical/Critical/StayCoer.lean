import Critical.StayIdentity
import Critical.ReadoutGap
import Critical.ReadoutLine
import Critical.TensorSolve

/-!
# Coercivity for heat damping in the first-contact argument

The multiplier on both sides of the imaginary perturbation is exactly
the half heat of the screened reference tensor. The gap supplies the
initial inverse bound, and the same two form coefficients work along
the entire segment to the heat-damped operator.
-/
noncomputable section
namespace Critical.RealAxis.HeatData
open PAM4D FixedMass Readout HeatSymbol
open scoped FixedMass InnerProductSpace ComplexConjugate ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

private theorem diagonal {T : Op} {b : Grid 4 → ℝ}
    (ht : ∀ u k, (torusOperatorFourierBasis 1).repr (T u) k =
      (b k : ℂ) * (torusOperatorFourierBasis 1).repr u k) (u : UnitTorusL2) :
    HasSum (fun k : Grid 4 => b k * ‖(torusOperatorFourierBasis 1).repr u k‖^2)
      (⟪T u,u⟫_ℂ).re := by
  let e := (torusOperatorFourierBasis 1).repr
  have hs : HasSum (fun k : Grid 4 => ⟪e (T u) k,e u k⟫_ℂ) ⟪e (T u),e u⟫_ℂ :=
    lp.hasSum_inner _ _
  rw [← e.inner_map_map (T u) u]
  apply (hs.mapL Complex.reCLM).congr_fun
  intro k
  change _ = (⟪e (T u) k,e u k⟫_ℂ).re
  rw [show e (T u) k = (b k:ℂ) • e u k from ht u k,inner_smul_left,Complex.conj_ofReal,
    Complex.re_ofReal_mul]
  exact congrArg (b k * ·) (norm_sq_eq_re_inner (𝕜 := ℂ) (e u k))

variable {z : Sample} {s δ η : ℝ} (h : HeatData z s)

theorem heatSquare_repr (u : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr ((z.P*z.P) u) k =
      (freeHeatSymbol (time s) (h.d.ω k) : ℂ) * (torusOperatorFourierBasis 1).repr u k := by
  rw [ContinuousLinearMap.mul_apply,h.P_repr,h.P_repr,← mul_assoc,← Complex.ofReal_mul]
  unfold freeHeatSymbol
  rw [← Real.exp_add]
  congr 3
  ring

include h in
theorem heatSquare_real (u : UnitTorusL2) : (⟪(z.P*z.P) u,u⟫_ℂ).im = 0 := by
  let e := (torusOperatorFourierBasis 1).repr
  apply Complex.conj_eq_iff_im.mp
  rw [inner_conj_symm,← e.inner_map_map u,← e.inner_map_map ((z.P*z.P) u),
    lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  change ⟪e u k,e ((z.P*z.P) u) k⟫_ℂ = ⟪e ((z.P*z.P) u) k,e u k⟫_ℂ
  simp only [e,h.heatSquare_repr]
  simp only [← smul_eq_mul,inner_smul_right,inner_smul_left,Complex.conj_ofReal]

theorem heatSquare_correction (hδ : 0 < δ) (u : UnitTorusL2) :
    time s * (⟪h.d.L s u,u⟫_ℂ).re ≤ δ/2*‖u‖^2 + gapCost δ*(⟪(z.P*z.P) u,u⟫_ℂ).re := by
  have ht := time_pos s
  have hl (v : UnitTorusL2) (k : Grid 4) :
      (torusOperatorFourierBasis 1).repr (h.d.L s v) k =
        (correctionSymbol (time s) (h.d.ω k) : ℂ) * (torusOperatorFourierBasis 1).repr v k := by
    rw [L,torusFourierMultiplier_repr]
  have hn : HasSum (fun k : Grid 4 => ‖(torusOperatorFourierBasis 1).repr u k‖^2) (‖u‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,LinearIsometryEquiv.norm_map] using
      lp.hasSum_norm (by norm_num : (0:ℝ) < (2:ℝ≥0∞).toReal)
        ((torusOperatorFourierBasis 1).repr u)
  have hx := (diagonal hl u).mul_left (time s)
  have hp := (diagonal h.heatSquare_repr u).mul_left (gapCost δ)
  refine hasSum_le (fun k => ?_) hx ((hn.mul_left (δ/2)).add hp)
  have hk := h.d.pos k
  have hc := correction_pointwise (κ := 2) (y := h.d.ω k) ht hk hδ
    (by norm_num) (by linarith only [hk])
  rw [show (8:ℝ)*2 = 16 by norm_num] at hc
  simp only [← mul_assoc,← add_mul]
  exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

include h in
theorem heatDamp_form (η : ℝ)
    (hr : ∀ u, (⟪z.B u,(u:UnitTorusL2)⟫_ℂ).im = 0) (u : UnitTorusDomain) :
    let b := ⟪heatDamp z.B z.P (Complex.I*(η:ℂ)) u,(u:UnitTorusL2)⟫_ℂ
    b.re = (⟪z.B u,(u:UnitTorusL2)⟫_ℂ).re ∧
      b.im = η * (⟪(z.P*z.P) u,(u:UnitTorusL2)⟫_ℂ).re := by
  let x := (u : UnitTorusL2)
  let b := ⟪z.B u - (Complex.I*(η:ℂ)) • (z.P*z.P) x,x⟫_ℂ
  change b.re = _ ∧ b.im = _
  simp only [b,x,inner_sub_left,inner_smul_left,map_mul,Complex.conj_I,Complex.conj_ofReal,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,
    Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,hr,h.heatSquare_real]
  constructor <;> ring

theorem heatDamp_lower (hδ : 0 < δ)
    (hg : ∀ u : UnitTorusDomain, δ*‖(u:UnitTorusL2)‖^2 ≤
      time s*(⟪h.d.screened s z.B u,(u:UnitTorusL2)⟫_ℂ).re)
    (u : UnitTorusDomain) : δ/2*‖(u:UnitTorusL2)‖^2 ≤
    time s*(⟪z.B u,(u:UnitTorusL2)⟫_ℂ).re + gapCost δ*(⟪(z.P*z.P) u,(u:UnitTorusL2)⟫_ℂ).re := by
  have hh := hg u
  rw [screened_apply,inner_add_left,Complex.add_re] at hh
  linarith only [hh,h.heatSquare_correction hδ (u:UnitTorusL2)]

def heatDamp_entrance (hδ : 0 < δ) (hη : 0 < η) (hsmall : time s * η ≤ 1)
    (hr : ∀ u, (⟪z.B u,(u:UnitTorusL2)⟫_ℂ).im = 0)
    (hg : ∀ u : UnitTorusDomain, δ*‖(u:UnitTorusL2)‖^2 ≤
      time s*(⟪h.d.screened s z.B u,(u:UnitTorusL2)⟫_ℂ).re) :
    Entrance (heatDamp z.B z.P (Complex.I*(η:ℂ))) ((2/δ*(1+gapCost δ))/η) where
  A := h.d.screened s z.B
  R := h.R
  H := -h.d.L s - (Complex.I*(η:ℂ)) • (z.P*z.P)
  a := 2/δ*time s
  b := 2/δ*(gapCost δ/η)
  reference := h.screen
  shift u := by
    change z.B u - (Complex.I*(η:ℂ)) • (z.P*z.P) u = _
    rw [screened_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.smul_apply]
    abel
  start u := by
    rw [screened_real hr,mul_zero,add_zero]
    calc
      _ = 2/δ * (δ/2 * ‖(u : UnitTorusL2)‖^2) := by field_simp; ring
      _ ≤ _ := by
        rw [mul_assoc (2/δ) (time s)]
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (hg u)) (by positivity)
        linarith only [mul_nonneg hδ.le (sq_nonneg ‖(u : UnitTorusL2)‖)]
  finish u := by
    obtain ⟨he,hi⟩ := h.heatDamp_form η hr u
    rw [he,hi]
    calc
      _ = 2/δ * (δ/2 * ‖(u : UnitTorusL2)‖^2) := by field_simp; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (h.heatDamp_lower hδ hg u)
        (by positivity : 0 ≤ 2/δ)).trans_eq (by field_simp; ring)
  bound := by
    have hc := gapCost_pos δ
    have ht := time_pos s
    rw [abs_of_pos (by positivity : 0 < 2/δ*time s),abs_of_pos (by positivity : 0 < 2/δ*(gapCost δ/η)),
      ← mul_add, mul_div_assoc]
    rw [add_div]
    exact mul_le_mul_of_nonneg_left (add_le_add_right ((le_div_iff₀ hη).mpr hsmall) _) (by positivity)

variable (hδ : 0 < δ) (hη : 0 < η) (hsmall : time s * η ≤ 1)
  (hr : ∀ u, (⟪z.B u,(u:UnitTorusL2)⟫_ℂ).im = 0)
  (hg : ∀ u : UnitTorusDomain, δ*‖(u:UnitTorusL2)‖^2 ≤
    time s*(⟪h.d.screened s z.B u,(u:UnitTorusL2)⟫_ℂ).re)

include h hδ hη hsmall hr hg
theorem heatDamp_resolved :
    IsDomainInverse (heatDamp z.B z.P (Complex.I*(η:ℂ)))
        (resolved (heatDamp z.B z.P (Complex.I*(η:ℂ)))) ∧
      ‖resolved (heatDamp z.B z.P (Complex.I*(η:ℂ)))‖ ≤ (2/δ*(1+gapCost δ))/η :=
  (h.heatDamp_entrance hδ hη hsmall hr hg).resolved_spec

theorem heatDamp_inverse :
    ∃ X : Op, IsDomainInverse (heatDamp z.B z.P (Complex.I*(η:ℂ))) X ∧
      ‖X‖ ≤ (2/δ*(1+gapCost δ))/η :=
  (h.heatDamp_entrance hδ hη hsmall hr hg).solve

end Critical.RealAxis.HeatData

namespace Critical.RealAxis
open PAM4D FixedMass Readout MeasureTheory
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

theorem heatDamp_eq (B : Hamiltonian) (P : Op) (c : ℂ) :
    heatDamp B P c = B + ((-c) • (P*P)).toLinearMap.comp UnitTorusDomain.subtype := by
  apply LinearMap.ext
  intro u
  change B u - c • (P*P) u = B u + (-c) • (P*P) u
  rw [neg_smul,sub_eq_add_neg]

theorem heatDamp_measurable {Ω : Type*} [MeasurableSpace Ω] (d : Modes.Sample Ω)
    (P : Op) (c : ℂ) {X : Ω → Op}
    (h : ∀ ω, IsDomainInverse (heatDamp (d.A ω) P c) (X ω)) : Measurable X := by
  apply d.inverse_measurable ((-c) • (P*P))
  intro ω
  rw [← heatDamp_eq]
  exact h ω

end Critical.RealAxis
