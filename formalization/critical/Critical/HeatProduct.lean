import Critical.HeatCube

/-!
# Identification of the cubic vector with a pointwise product

Absolute summability gives continuous representatives on the unit torus.
Frequency conservation for the characters then identifies the rescaled
convolution with the ordinary cube of this representative.
-/
noncomputable section
namespace Critical.ShortTest.HeatVectors
open PAM4D FixedMass MeasureTheory
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

private def term (c : Grid 4 → ℝ) (k : Grid 4) : C(UnitTorus,ℂ) :=
  (c k : ℂ) • torusFourierMonomial (L := 1) k

private theorem mono_norm (k : Grid 4) (x : UnitTorus) :
    ‖torusFourierMonomial k x‖ = 1 := by
  simp [torusFourierMonomial,norm_prod,Circle.norm_coe]

private theorem term_summable {c : Grid 4 → ℝ} (hc : Summable c) (hn : 0 ≤ c) :
    Summable (term c) := by
  apply Summable.of_norm_bounded _ hc
  intro k
  apply (ContinuousMap.norm_le _ (hn k)).mpr
  intro x
  rw [term,ContinuousMap.smul_apply,smul_eq_mul,norm_mul,mono_norm,mul_one,
    Complex.norm_real,Real.norm_of_nonneg (hn k)]

private theorem series_ae {c : Grid 4 → ℝ} (hc : Summable c) (hn : 0 ≤ c)
    {u : UnitTorusL2} (hu : ∀ k, (torusOperatorFourierBasis 1).repr u k = (c k : ℂ)) :
    ⇑u =ᵐ[(volume : Measure UnitTorus)] ⇑(∑' k, term c k) := by
  let η := ContinuousMap.toLp (E := ℂ) 2 (volume : Measure UnitTorus) ℂ
  have he : η (∑' k, term c k) = u := by
    apply ((term_summable hc hn).hasSum.mapL η).unique
    apply ((torusOperatorFourierBasis 1).hasSum_repr u).congr_fun
    intro k
    rw [term,map_smul,hu,torusOperatorFourierBasis_apply]
    unfold η
    rw [torusOperatorMode_toLp,one_pow,Complex.ofReal_one,one_smul]
  rw [← he]
  exact ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (volume : Measure UnitTorus) _

private theorem series_eval {c : Grid 4 → ℝ} (hc : Summable c) (hn : 0 ≤ c)
    (x : UnitTorus) :
    (∑' k, term c k) x = ∑' k, (c k : ℂ) * torusFourierMonomial k x :=
  (ContinuousMap.evalCLM ℂ x).map_tsum (term_summable hc hn)

def ψContinuous (w : ℝ) (z : Record.Box) : C(UnitTorus,ℂ) :=
  ∑' k, term (ψCoeff w z) k

variable {w : ℝ} (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)

theorem ψ_ae :
    ⇑(ψ hw h₁ z) =ᵐ[(volume : Measure UnitTorus)] ⇑(ψContinuous w z) :=
  series_ae (ψCoeff_summable hw h₁ z) (ψCoeff_nonneg w z) (ψ_coeff hw h₁ z)

include hw h₁ in
theorem ψContinuous_bound (x : UnitTorus) :
    ‖ψContinuous w z x‖ ≤ ∑' k, ψCoeff w z k := by
  have hs := ψCoeff_summable hw h₁ z
  rw [ψContinuous,series_eval hs (ψCoeff_nonneg w z)]
  have h (k : Grid 4) :
      ‖(ψCoeff w z k : ℂ) * torusFourierMonomial k x‖ = ψCoeff w z k := by
    rw [norm_mul,mono_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg (ψCoeff_nonneg w z k)]
  exact (norm_tsum_le_tsum_norm (by simp_rw [h]; exact hs)).trans_eq (tsum_congr h)

private def reindex : (Grid 4 × (Grid 4 × Grid 4)) ≃ ((Grid 4 × Grid 4) × Grid 4) where
  toFun p := (p.2,p.1-p.2.1-p.2.2)
  invFun p := (p.2+p.1.2+p.1.1,p.1)
  left_inv p := by simp
  right_inv p := by simp

private theorem modes_product (k i j : Grid 4) (x : UnitTorus) :
    torusFourierMonomial i x * torusFourierMonomial j x * torusFourierMonomial (k-i-j) x =
      torusFourierMonomial k x := by
  rw [← ContinuousMap.mul_apply,← torusFourierMonomial_add,← ContinuousMap.mul_apply,
    ← torusFourierMonomial_add,show i+j+(k-i-j) = k by abel]

include hw h₁ in
private theorem cube_eval (x : UnitTorus) :
    (∑' k, term (ψCubeCoeff w z) k) x = ((w^4:ℝ):ℂ) * (ψContinuous w z x)^3 := by
  let v (k : Grid 4) := (ψCoeff w z k : ℂ) * torusFourierMonomial k x
  have hs := ψCoeff_summable hw h₁ z
  have hn : Summable (fun k => ‖v k‖) := by
    simp only [v,norm_mul,mono_norm,mul_one,Complex.norm_real,
      Real.norm_of_nonneg (ψCoeff_nonneg w z _)]
    exact hs
  let f (p : (Grid 4 × Grid 4) × Grid 4) := v p.1.1 * v p.1.2 * v p.2
  let g (p : Grid 4 × (Grid 4 × Grid 4)) := v p.2.1 * v p.2.2 * v (p.1-p.2.1-p.2.2)
  have hf : Summable f := ((hn.mul_norm hn).mul_norm hn).of_norm
  have hg : Summable g := reindex.summable_iff.mpr hf
  have hp : (ψContinuous w z x)^3 = ∑' p, g p := by
    have he : ψContinuous w z x = ∑' k, v k := series_eval hs (ψCoeff_nonneg w z) x
    rw [he,pow_succ _ 2,sq,tsum_mul_tsum_of_summable_norm hn hn,
      tsum_mul_tsum_of_summable_norm (hn.mul_norm hn) hn]
    exact (reindex.tsum_eq f).symm
  have ht := ψCube_sums hw h₁ z
  rw [series_eval ht.2 (ψCubeCoeff_nonneg w z),hp,hg.tsum_prod,← tsum_mul_left]
  refine tsum_congr fun k => ?_
  let b (p : Grid 4 × Grid 4) := ψCoeff w z p.1 * ψCoeff w z p.2 * ψCoeff w z (k-p.1-p.2)
  have hb : ((∑' p, b p : ℝ):ℂ) = ∑' p, (b p : ℂ) :=
    Complex.ofRealCLM.map_tsum (ht.1 k)
  rw [ψCubeCoeff,Complex.ofReal_mul,hb,mul_assoc]
  congr 1
  rw [← tsum_mul_right]
  refine tsum_congr fun p => ?_
  change (b p : ℂ) * torusFourierMonomial k x = v p.1 * v p.2 * v (k-p.1-p.2)
  rw [← modes_product k p.1 p.2]
  simp only [b,v,Complex.ofReal_mul]
  ring

theorem ψCube_ae :
    ∀ᵐ x ∂(volume : Measure UnitTorus),
      ψCube hw h₁ z x = ((w^4:ℝ):ℂ) * (ψ hw h₁ z x)^3 := by
  have hc := series_ae (ψCube_sums hw h₁ z).2 (ψCubeCoeff_nonneg w z) (ψCube_repr hw h₁ z)
  filter_upwards [hc,ψ_ae hw h₁ z] with x hx hψ
  rw [hx,hψ,cube_eval hw h₁ z]

end Critical.ShortTest.HeatVectors
