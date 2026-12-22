import Critical.LoopMatchedMode

/-! A scale-free bound for the unmarked initial kinetic symbol.
Dilation gives a derivative of size O(x / σ²) at smoothing radius
x ≤ σ, and the reading at the right endpoint has unit relative width. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference
open Filter MeasureTheory Set FixedMass PAM4D Modes
open scoped Topology
set_option maxHeartbeats 420000
local notation "I" => Grid 4
variable {ε σ B ℓ N : ℝ} {Q : KineticMatrix} {k : I}
variable {m : UnitTorusMollifier}

theorem Matched.shape_derivative (he : 0 < ε) (h : Matched m ε (σ^2) ℓ Q k B) :
    HasDerivAt (fun x => read m x (σ^2) Q k)
      (readJet m ε (σ^2) Q k * (-ε⁻¹)) ε := by
  let f := fun t => read m (ε * Real.exp (-t)) (σ^2) Q k
  let g := fun x => Real.log ε - Real.log x
  have hg : HasDerivAt g (-ε⁻¹) ε := (Real.hasDerivAt_log he.ne').const_sub _
  have hf : HasDerivAt f (readJet m ε (σ^2) Q k) (g ε) := by
    rw [show g ε = 0 by unfold g; ring]
    exact h.deriv
  refine (hf.comp ε hg).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds he] with x hx
  simp only [Function.comp_apply,f,g,neg_sub,Real.exp_sub,Real.exp_log he,Real.exp_log hx]
  rw [mul_div_cancel₀ _ he.ne']

theorem shape_uniform_read (hB : 0 < B) (he : 0 < ε) (hs : ε ≤ σ)
    (h : ∀ x ∈ Icc ε σ, Matched m x (σ^2) (σ/x) Q k B) :
    |read m ε (σ^2) Q k| ≤ 2*B := by
  have hp := he.trans_le hs
  have hd : ∀ x ∈ Icc ε σ, HasDerivWithinAt (fun t => read m t (σ^2) Q k)
      ((fun y => readJet m y (σ^2) Q k * (-y⁻¹)) x) (Icc ε σ) x :=
    fun x hx => ((h x hx).shape_derivative (he.trans_le hx.1)).hasDerivWithinAt
  have hl := (convex_Icc ε σ).norm_image_sub_le_of_norm_hasDerivWithin_le hd (C:=B/σ)
    (by
      intro x hx
      have hx' := he.trans_le hx.1
      rw [Real.norm_eq_abs,abs_mul,abs_neg,abs_inv,abs_of_pos hx']
      refine (mul_le_mul_of_nonneg_right (h x hx).speed (inv_nonneg.mpr hx'.le)).trans ?_
      calc
        _ = B*x/σ^2 := by field_simp; ring
        _ ≤ B*σ/σ^2 := by gcongr; exact hx.2
        _ = _ := by field_simp; ring)
    (right_mem_Icc.mpr hs) (left_mem_Icc.mpr hs)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_sub_comm ε σ,abs_of_nonneg (sub_nonneg.mpr hs)] at hl
  have hb := (h σ (right_mem_Icc.mpr hs)).size
  rw [div_self hp.ne',one_pow,mul_one] at hb
  have hh : B/σ*(σ-ε) ≤ B := (mul_le_mul_of_nonneg_left (sub_le_self σ he.le)
    (by positivity : 0 ≤ B/σ)).trans_eq (div_mul_cancel₀ B hp.ne')
  linarith only [hl,hb,hh,abs_sub_abs_le_abs_sub (read m ε (σ^2) Q k) (read m σ (σ^2) Q k)]

theorem shape_read (m : UnitTorusMollifier) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N in atTop, ∀ {ε σ : ℝ} {Q : KineticMatrix} {k : I},
    0 < ε → ε ≤ σ → σ ≤ Real.exp (-N) → (σ/ε)^8 ≤ Real.sqrt N →
    matrixCube Q (2/Real.sqrt N) → Short k → |read m ε (σ^2) Q k| ≤ B := by
  obtain ⟨B,hB,h⟩ := matched m
  refine ⟨2*B,by positivity,?_⟩
  filter_upwards [h] with N hN
  intro ε σ Q k he hs hu hq hc hk
  refine shape_uniform_read hB he hs (fun x hx => ?_)
  have hx' := he.trans_le hx.1
  have hp := he.trans_le hs
  have hm : N ≤ -Real.log x := by
    have hh := Real.log_le_log hx' (hx.2.trans hu)
    rw [Real.log_exp] at hh
    linarith only [hh]
  have hi : (σ/x)^8 ≤ Real.sqrt N :=
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left hp.le he hx.1) _).trans hq
  have ht := hN hm ((one_le_div hx').mpr hx.2) hi hc hk
  rw [neg_neg,Real.exp_log hx',mul_div_cancel₀ _ hx'.ne'] at ht
  exact ht

end Critical.TwoLoop.Return.Difference
end