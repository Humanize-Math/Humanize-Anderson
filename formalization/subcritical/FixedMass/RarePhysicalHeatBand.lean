import FixedMass.RareLowFrequency
import FixedMass.RareTightFreeOperators
import FixedMass.RareHeatContinuity

/-! Physical heat bands at a fixed relative radius on growing tori. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000
local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def rareTorusHeatBand (L m α τ : ℝ) [Fact (0 < L)] (hα : 0 ≤ α) (hτ : 0 ≤ τ) :
    PhysicalTorusOperator L :=
  torusFourierHeat (α*τ) (mul_nonneg hα hτ) -
    (Real.exp (-(τ*m)) : ℂ) • torusFourierHeat ((1+α)*τ) (mul_nonneg (by positivity) hτ)

theorem rareTorusHeatBand_rescale (L : ℝ) [Fact (0 < L)] {m α τ : ℝ} (hα : 0 ≤ α) (hτ : 0 < τ) :
    rareTransportOperator L (terminalSmoothing α τ hα hτ * (1-massiveHeat m τ hτ)) =
      rareTorusHeatBand L (m/L^2) α (L^2*τ) hα (mul_nonneg (sq_nonneg L) hτ.le) := by
  have hL : 0 < L := Fact.out
  ext f : 1
  obtain ⟨g,rfl⟩ := (rareTorusRescaling L).surjective f
  rw [rareTransportOperator_apply]
  apply (torusOperatorFourierBasis L).repr.injective
  ext k
  let x := squareSum (periodicFrequency 1 k)
  have hx := squareSum_periodicFrequency_scale L k
  have h₁ : α*(L^2*τ)*(x/L^2) = α*τ*x := by field_simp [hL.ne']; ring
  have h₂ : (1+α)*(L^2*τ)*(x/L^2) = (1+α)*τ*x := by field_simp [hL.ne']; ring
  have h₃ : L^2*τ*(m/L^2) = τ*m := by field_simp [hL.ne']; ring
  rw [rareTorusHeatBand,rareTorusRescaling_repr]
  simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
    terminalSmoothing_repr,massiveHeat_repr,torusFourierHeat_repr,torusHeatSymbol,freeHeatSymbol,
    map_sub,map_smul,ContinuousLinearMap.smul_apply,lp.coeFn_sub,lp.coeFn_smul,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,← Complex.ofReal_mul,← Complex.ofReal_neg,← Complex.ofReal_exp,hx,
    rareTorusRescaling_repr,neg_mul]
  change (Real.exp (-(α*τ*x)) : ℂ) * (torusOperatorFourierBasis 1).repr g k -
    (Real.exp (-(α*τ*x)) : ℂ) *
      ((Real.exp (-(τ*(m+x))) : ℂ) * (torusOperatorFourierBasis 1).repr g k) =
    (Real.exp (-(α*(L^2*τ)*(x/L^2))) : ℂ) * (torusOperatorFourierBasis 1).repr g k -
      (Real.exp (-(L^2*τ*(m/L^2))) : ℂ) *
        ((Real.exp (-((1+α)*(L^2*τ)*(x/L^2))) : ℂ) * (torusOperatorFourierBasis 1).repr g k)
  rw [h₁,h₂,h₃,← mul_assoc,← mul_assoc,← Complex.ofReal_mul,← Complex.ofReal_mul,
    ← Real.exp_add,← Real.exp_add]
  congr 3
  ring

theorem tendsto_rareCenteredHeatBand_of_tight_weak
    (L m s : ℕ → ℝ) (hL₀ : ∀ n, Fact (0 < L n)) (hs₀ : ∀ n, 0 < s n) {t α : ℝ} (ht : 0 < t)
    (hα : 0 < α) (hL : Tendsto L atTop atTop) (hm : Tendsto m atTop (𝓝 0)) (hs : Tendsto s atTop (𝓝 t))
    (u : ℕ → EuclideanRealL2) (f : EuclideanRealL2) {B : ℝ} (hB : 0 ≤ B)
    (hU : ∀ n, ‖u n‖ ≤ B)
    (hWeak : ∀ q : EuclideanRealL2, Tendsto (fun n => ⟪q,u n⟫_ℝ) atTop (𝓝 ⟪q,f⟫_ℝ))
    (hTight : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop,
      (∫ x in (Metric.closedBall 0 R)ᶜ, u n x ^ (2 : ℕ)) < ε ^ 2) :
    Tendsto (fun n => @rareCenteredRealize (L n) (hL₀ n)
      (@rareTorusHeatBand (L n) (m n) α (s n) (hL₀ n) hα.le (hs₀ n).le) (u n))
      atTop (𝓝 (rareEuclideanHeatAtTime (α*t) f-rareEuclideanHeatAtTime ((1+α)*t) f)) := by
  let a (n : ℕ) := α*s n
  let b (n : ℕ) := (1+α)*s n
  have ha (n : ℕ) : 0 < a n := mul_pos hα (hs₀ n)
  have hb (n : ℕ) : 0 < b n := mul_pos (by positivity) (hs₀ n)
  have h₁ := tendsto_rareCenteredHeat_strong_of_tight_weak L a hL₀ ha (mul_pos hα ht) hL
    (hs.const_mul α) u f hB hU hWeak hTight
  have h₂ := tendsto_rareCenteredHeat_strong_of_tight_weak L b hL₀ hb (mul_pos (by positivity : 0 < 1+α) ht)
    hL (hs.const_mul (1+α)) u f hB hU hWeak hTight
  have hc : Tendsto (fun n => Real.exp (-(s n*m n))) atTop (𝓝 1) := by
    simpa only [mul_zero,neg_zero,Real.exp_zero,Function.comp_def] using
      (Real.continuous_exp.tendsto (-(t*0))).comp (hs.mul hm).neg
  have h := h₁.sub (hc.smul h₂)
  simp only [one_smul] at h
  rw [rareEuclideanHeatAtTime,dif_pos (mul_pos hα ht),rareEuclideanHeatAtTime,
    dif_pos (mul_pos (by positivity : 0 < 1+α) ht)]
  refine h.congr' (.of_forall fun n => ?_)
  letI : Fact (0 < L n) := hL₀ n
  change _ = rareCenteredRealize (rareTorusHeatBand (L n) (m n) α (s n) hα.le (hs₀ n).le) (u n)
  rw [rareTorusHeatBand,show (Real.exp (-(s n*m n)) : ℂ) • torusFourierHeat (L := L n) (b n) (hb n).le =
    (Real.exp (-(s n*m n)) : ℝ) • torusFourierHeat (L := L n) (b n) (hb n).le from rfl,
    map_sub,map_smul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply]
  rfl

end FixedMass
