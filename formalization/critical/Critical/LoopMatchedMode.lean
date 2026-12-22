import Critical.LoopMatched

/-! The Fourier coefficients of the product of the covariance
and the short Green kernel, differentiated at fixed heat time. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference
open Filter MeasureTheory Set FixedMass PAM4D Modes
open scoped Topology ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => Grid 4
local notation "X" => Coordinates 4
variable {t τ η ε L ℓ C N T : ℝ} {Q : KineticMatrix} {k d : I}

variable (m : UnitTorusMollifier)
variable {g w : ℝ}

def covarianceJet (m : UnitTorusMollifier) (ε g w : ℝ) (k : I) :=
  g^2*change m ε k + w*covariance m ε k

def shifted (m : UnitTorusMollifier) (ε τ : ℝ) (Q : KineticMatrix) (d : I) :=
  ∑' k, cutoffGreenSymbol τ (matrixSymbol Q (k+d)) * covariance m ε k

def mode (m : UnitTorusMollifier) (ε τ : ℝ) (Q : KineticMatrix) (g w : ℝ) (d : I) :=
  ∑' k, cutoffGreenSymbol τ (matrixSymbol Q (k+d)) * covarianceJet m ε g w k

structure ModesAt (ε τ : ℝ) (Q : KineticMatrix) (g w : ℝ) : Prop where
  value : ∀ d, HasSum (fun k => cutoffGreenSymbol τ (matrixSymbol Q (k+d)) *
    covariance m ε k) (shifted m ε τ Q d)
  jet : ∀ d, HasSum (fun k => cutoffGreenSymbol τ (matrixSymbol Q (k+d)) *
    covarianceJet m ε g w k) (mode m ε τ Q g w d)
  deriv : ∀ d, HasDerivAt (fun h => (g^2+h*w)*shifted m (ε * Real.exp (-h)) τ Q d)
    (mode m ε τ Q g w d) 0

theorem eventual_modes :
    ∀ᶠ N : ℝ in atTop, ∀ {M τ g w : ℝ} {Q : KineticMatrix},
    N ≤ M → 0 < τ → matrixCube Q (2/Real.sqrt N) →
    ModesAt m (Real.exp (-M)) τ Q g w := by
  obtain ⟨_,_,h⟩ := covariance_bound m
  obtain ⟨R,hR⟩ := eventually_atTop.1 (uniform_change m)
  filter_upwards [eventually_ge_atTop (4096:ℝ),eventually_ge_atTop R,
    eventually_ge_atTop (4*m.radius)] with N hn hr hx
  intro M τ g w Q hm ht hQ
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
  obtain ⟨U,hU,hb⟩ := hR L (hr.trans hl)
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

variable {m}
theorem ModesAt.delta (h : ModesAt m ε τ Q g w) (r : Matched m ε τ ℓ Q d C) :
    2*mode m ε τ Q g w 0 - mode m ε τ Q g w d - mode m ε τ Q g w (-d) =
    g^2*readJet m ε τ Q d + w*read m ε τ Q d := by
  refine ((((h.jet 0).mul_left 2).sub (h.jet d)).sub (h.jet (-d))).unique ?_
  refine ((r.jet.mul_left (g^2)).add (r.value.mul_left w)).congr_fun ?_
  intro k
  simp only [covarianceJet,green,sub_eq_add_neg,add_zero]
  ring


end Critical.TwoLoop.Return.Difference
