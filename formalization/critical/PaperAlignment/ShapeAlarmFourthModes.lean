import PaperAlignment.ShapeSegment
import Critical.LoopMatchedMode

/-! Quadratic interpolation of covariance and of the heat-scale derivative.
Three fixed mollifiers give a common threshold for the segment. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference
open Filter MeasureTheory Set FixedMass PAM4D Modes
open FinitePart
open scoped Topology ComplexConjugate
set_option maxHeartbeats 480000
local notation "I" => Grid 4
variable (φ ψ : UnitTorusMollifier) {t : ℝ}

def blendHalf := segment φ ψ (1/2) (by constructor <;> norm_num)

theorem blend_covariance (ht : t ∈ Icc (0:ℝ) 1) (ε : ℝ) (k : I) :
    covariance (segment φ ψ t ht) ε k =
      ((1-t)*(1-2*t))*covariance φ ε k + (t*(2*t-1))*covariance ψ ε k +
        (4*t*(1-t))*covariance (blendHalf φ ψ) ε k := by
  simp only [covariance,real_spectrum,blendHalf,segment_transform,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem blend_change (ht : t ∈ Icc (0:ℝ) 1) (ε : ℝ) (k : I) :
    change (segment φ ψ t ht) ε k =
      ((1-t)*(1-2*t))*change φ ε k + (t*(2*t-1))*change ψ ε k +
        (4*t*(1-t))*change (blendHalf φ ψ) ε k := by
  have ha := change_at (segment φ ψ t ht) ε 0 k
  have hb := (((change_at φ ε 0 k).const_mul ((1-t)*(1-2*t))).add
    ((change_at ψ ε 0 k).const_mul (t*(2*t-1)))).add
      ((change_at (blendHalf φ ψ) ε 0 k).const_mul (4*t*(1-t)))
  simp only [blend_covariance] at ha
  simpa only [neg_zero,Real.exp_zero,mul_one] using ha.unique hb

theorem blend_line :
    ∀ᶠ L : ℝ in atTop, ∀ {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1),
    ∃ U : Grid 4 → ℝ, Summable U ∧ ∀ k : Grid 4, ∀ s ∈ Icc (-1:ℝ) 1,
      |change (segment φ ψ t ht) (L⁻¹ * Real.exp (-s)) k| ≤ U k := by
  filter_upwards [uniform_change φ,uniform_change ψ,uniform_change (blendHalf φ ψ)] with L h₁ h₂ h₃
  intro t ht
  obtain ⟨U,hU,hu⟩ := h₁
  obtain ⟨V,hV,hv⟩ := h₂
  obtain ⟨W,hW,hw⟩ := h₃
  refine ⟨_,((hU.mul_left |(1-t)*(1-2*t)|).add (hV.mul_left |t*(2*t-1)|)).add
    (hW.mul_left |4*t*(1-t)|),?_⟩
  intro k s hs
  rw [blend_change]
  refine (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hu k s hs) (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hv k s hs) (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hw k s hs) (abs_nonneg _)

theorem segment_modes :
    ∀ᶠ N : ℝ in atTop, ∀ {t : ℝ} (ht₀ : t ∈ Icc (0:ℝ) 1) {M τ g w : ℝ} {Q : KineticMatrix},
    N ≤ M → 0 < τ → matrixCube Q (2/Real.sqrt N) →
    ModesAt (segment φ ψ t ht₀) (Real.exp (-M)) τ Q g w := by
  obtain ⟨R,hR⟩ := eventually_atTop.1 (blend_line φ ψ)
  filter_upwards [eventually_ge_atTop (4096:ℝ),eventually_ge_atTop R,
    eventually_ge_atTop (4*max φ.radius ψ.radius)] with N hn hr hx
  intro t ht₀ M τ g w Q hm ht hQ
  let m := segment φ ψ t ht₀
  obtain ⟨_,_,h⟩ := covariance_bound m
  let L := Real.exp M
  have hl : N ≤ L := hm.trans (by unfold L;linarith only [Real.add_one_le_exp M])
  have hs : 64 ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by linarith only [hn])
  have he : 2/Real.sqrt N ≤ 1/8 :=
    (div_le_iff₀ (by linarith only [hs])).mpr (by linarith only [hs])
  have hh : matrixCube Q (1/8) := fun i j => (hQ i j).trans he
  let K (k : I) := cutoffGreenSymbol τ (matrixSymbol Q k)
  have hk (k : I) : |K k| ≤ τ := by
    have hp : 0 < matrixSymbol Q k := (matrixHeat Q hh).pos k
    unfold K
    rw [abs_of_pos (cutoffGreenSymbol_pos ht hp)]
    exact cutoffGreenSymbol_le_time hp
  obtain ⟨U,hU,hb⟩ := hR L (hr.trans hl) ht₀
  have ic := (h (by linarith only [hn,hl]) (hx.trans hl)).1
  have hi (d : I) := (weighted ic (covariance_nn m L⁻¹) le_rfl (fun k => hk (k+d))).1
  have hz : (0:ℝ) ∈ Ioo (-1:ℝ) 1 := ⟨by norm_num,zero_lt_one⟩
  have hy (d k : I) (t : ℝ) (h' : t ∈ Ioo (-1:ℝ) 1) :
      ‖K (k+d) * change m (L⁻¹ * Real.exp (-t)) k‖ ≤ τ*U k := by
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (hk _) (hb k t (Ioo_subset_Icc_self h')) (abs_nonneg _) ht.le
  let A (d : I) := ∑' k, K (k+d) * change m L⁻¹ k
  have hj (d : I) : HasSum (fun k => K (k+d) * change m L⁻¹ k) (A d) := by
    apply Summable.hasSum
    refine Summable.of_norm_bounded _ (hU.mul_left τ) (fun k => ?_)
    simpa only [neg_zero,Real.exp_zero,mul_one] using hy d k 0 hz
  have hsum (d : I) : HasSum (fun k => K (k+d) * covarianceJet m L⁻¹ g w k)
      (g^2*A d+w*shifted m L⁻¹ τ Q d) := by
    refine (( (hj d).mul_left (g^2)).add ((hi d).hasSum.mul_left w)).congr_fun ?_
    intro k
    simp only [covarianceJet]
    ring
  rw [Real.exp_neg]
  refine ⟨fun d => (hi d).hasSum, fun d => (hsum d).summable.hasSum,?_⟩
  intro d
  have hy' := hasDerivAt_tsum_of_isPreconnected
    (g := fun k h => K (k+d) * covariance m (L⁻¹ * Real.exp (-h)) k)
    (g' := fun k h => K (k+d) * change m (L⁻¹ * Real.exp (-h)) k)
    (hU.mul_left τ) isOpen_Ioo isPreconnected_Ioo
    (fun k t _ => (change_at m _ t k).const_mul _) (hy d)
    hz (by simpa only [neg_zero,Real.exp_zero,mul_one] using hi d) hz
  have h₁ : HasDerivAt (fun h => shifted m (L⁻¹ * Real.exp (-h)) τ Q d) (A d) 0 := by
    simpa only [neg_zero,Real.exp_zero,mul_one] using hy'
  have h₂ : HasDerivAt (fun h => g^2+h*w) w (0:ℝ) := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const w).const_add (g^2))
  have h₃ : mode m L⁻¹ τ Q g w d = g^2*A d+w*shifted m L⁻¹ τ Q d := (hsum d).tsum_eq
  change HasDerivAt _ (mode m L⁻¹ τ Q g w d) _
  rw [h₃,add_comm]
  simpa only [neg_zero,Real.exp_zero,mul_one,zero_mul,add_zero] using h₂.mul h₁

end Critical.TwoLoop.Return.Difference
end
