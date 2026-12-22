import Critical.AnnulusFreeGradientTilt

noncomputable section
namespace Critical.Shield.Spatial.Gate
open PAM4D FixedMass MeasureTheory Metric Fourth Tangent.FreeSum
open scoped FixedMass InnerProductSpace ContinuousMap
local instance gradSchurFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "ν" => (volume : Measure UnitTorus)
variable {κ r R : ℝ}


variable {E F : Set UnitTorus} {ρ D : ℝ}

private theorem weight_square (hk : 0 < κ) (hr : 0 < r)
    (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hgap : ∀ x ∈ E, ∀ y, y ∉ F → Real.exp (-κ * (dist y x/r)) ≤ ρ^2)
    (Q U : C(UnitTorus,ℝ))
    (hu : ∀ x ∈ E, |U x| ≤ D * weightedEnergy κ r x Q) :
    restricted E U ^2 ≤ D^2 * (decayVolume hk * r^4 *
      (restricted F Q ^2 + ρ^2 * energy Q ^2)) := by
  let L (x y : UnitTorus) := Real.exp (-κ * (dist y x/r))
  let f (y : UnitTorus) := (Q y)^2
  let V := decayVolume hk * r^4
  let g (x y : UnitTorus) := (L x y)^2 * f y
  have hc : Continuous (Function.uncurry g) := by
    unfold Function.uncurry g L f
    fun_prop
  have hg := hc.integrable_of_hasCompactSupport
    (μ:=((ν).restrict E).prod ν) (HasCompactSupport.of_compactSpace _)
  have hf : Integrable f ν := (Q.continuous.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hb (x : UnitTorus) (hx : x ∈ E) :
      U x^2 ≤ D^2 * (∫ y, g x y ∂ν) := by
    have hu' := pow_le_pow_left₀ (abs_nonneg _) (hu x hx) 2
    rw [sq_abs,mul_pow,← tilt_energy,energy_sq] at hu'
    refine hu'.trans_eq ?_
    congr 1
    apply integral_congr_ae
    filter_upwards with y
    exact mul_pow (L x y) (Q y) 2
  have hd (y : UnitTorus) :
      (∫ x in E, g x y ∂ν) ≤ V * (F.indicator f y + ρ^2 * f y) := by
    have hi : Integrable (fun x => L x y) ν :=
      (show Continuous (fun x => L x y) by unfold L; fun_prop).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hnv : 0 ≤ F.indicator f y + ρ^2 * f y := by
      exact add_nonneg (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hgi : Integrable (fun x => g x y) ν :=
      (show Continuous (fun x => g x y) by unfold g L f; fun_prop).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    refine le_trans (setIntegral_mono_on hgi.integrableOn (hi.integrableOn.mul_const
      (F.indicator f y + ρ^2 * f y)) hE ?_) ?_
    · intro x hx
      unfold g
      rw [sq,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      by_cases hy : y ∈ F
      · rw [Set.indicator_of_mem hy]
        have hl : L x y ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr hk.le) (div_nonneg dist_nonneg hr.le))
        exact (mul_le_of_le_one_left (show 0 ≤ f y from sq_nonneg _) hl).trans
          (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
      rw [Set.indicator_of_not_mem hy,zero_add]
      exact mul_le_mul_of_nonneg_right (hgap x hx y hy) (sq_nonneg _)
    rw [integral_mul_const]
    refine mul_le_mul_of_nonneg_right ?_ hnv
    exact (setIntegral_le_integral hi (.of_forall fun _ => (Real.exp_pos _).le)).trans
      (decayVolume_bound hk hr y)
  rw [restricted_sq]
  have hi : Integrable (fun x => U x^2) ν := (U.continuous.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  refine (setIntegral_mono_on hi.integrableOn (hg.integral_prod_left.const_mul _) hE hb).trans ?_
  rw [integral_const_mul]
  simp only [Function.uncurry]
  rw [integral_integral_swap hg]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (integral_mono hg.integral_prod_right
    (((hf.indicator hF).add (hf.const_mul (ρ^2))).const_mul V) hd).trans_eq ?_
  simp only [Pi.add_apply,integral_const_mul,integral_add (hf.indicator hF) (hf.const_mul (ρ^2)),
    integral_indicator hF,restricted_sq,energy_sq,V,f]

theorem localized_energy (hk : 0 < κ) (hr : 0 < r)
    (hE : MeasurableSet E) (hF : MeasurableSet F)
    (hgap : ∀ x ∈ E, ∀ y, y ∉ F → Real.exp (-κ * (dist y x/r)) ≤ ρ^2)
    (hρ : 0 ≤ ρ) (hD : 0 ≤ D) (Q U : C(UnitTorus,ℝ))
    (hu : ∀ x ∈ E, |U x| ≤ D * weightedEnergy κ r x Q) :
    restricted E U ≤ D * Real.sqrt (decayVolume hk) * r^2 *
      (restricted F Q + ρ * energy Q) := by
  have he := energy_nn Q
  have hf := restricted_nn F Q
  apply le_of_sq_le_sq _ (by positivity)
  refine (weight_square hk hr hE hF hgap Q U hu).trans ?_
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (decayVolume_nn hk),← pow_mul]
  have hh : restricted F Q ^ 2 + ρ^2 * energy Q ^ 2 ≤
      (restricted F Q + ρ*energy Q)^2 := by
    rw [← mul_pow]
    nlinarith only [mul_nonneg hf (mul_nonneg hρ he)]
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (by have := decayVolume_nn hk; positivity)

end Critical.Shield.Spatial.Gate
