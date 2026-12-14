import FixedMass.PhysicalPointMeanScale
import FixedMass.PhysicalLatePointMean
import FixedMass.PhysicalPointMeanSmallThreshold

/-! The first-cumulant contribution and the comparable-scale mean
increments fit the same small-threshold budget of §8.2. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000 in
theorem exists_physicalPointMean_clockBudget
    {strength A B C γ N : ℝ} (hstrength : 0 < strength) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hγ : 0 < γ) (hN : 0 ≤ N) (k₀ j : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {L profile : ℝ}, 1 ≤ L → 0 ≤ profile →
      profile ≤ A*(1+Real.log L)^j/L →
      let H := (2/γ)*Real.log L
      0 ≤ H ∧
      B*((1+H)^8*profile+Real.exp (-(γ/2)*H))+
        N*C*((roughThreshold strength L k₀)^2+L⁻¹) ≤
      D*(1+Real.log L)^(max (8+j) (2*k₀))/L := by
  let Z := max 1 (2/γ)
  let D := B*(Z^8*A+1)+N*C*(strength^2+1)
  have hZ : 0 < Z := zero_lt_one.trans_le (le_max_left _ _)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨D,hD,?_⟩
  intro L profile hL hp hProfile H
  have hLog := Real.log_nonneg hL
  let w := 1+Real.log L
  have hw : 1 ≤ w := le_add_of_nonneg_right hLog
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hH : 0 ≤ H := mul_nonneg (by positivity) hLog
  refine ⟨hH,?_⟩
  have hW : 1+H ≤ Z*w := by
    change 1+(2/γ)*Real.log L ≤ Z*(1+Real.log L)
    have h := add_le_add (le_max_left 1 (2/γ)) (mul_le_mul_of_nonneg_right (le_max_right 1 (2/γ)) hLog)
    rw [mul_add,mul_one]
    exact h
  have hExp : Real.exp (-(γ/2)*H) = L⁻¹ := by
    rw [show -(γ/2)*H = -Real.log L by dsimp only [H]; field_simp [hγ.ne'] <;> ring,
      Real.exp_neg,Real.exp_log hL₀]
  have hT : (roughThreshold strength L k₀)^2 = strength^2*w^(2*k₀)/L := by
    rw [roughThreshold,mul_pow,mul_pow,← Real.rpow_mul_natCast hL₀.le,
      show -(1:ℝ)/2*((2:ℕ):ℝ) = -1 by norm_num,Real.rpow_neg_one,← pow_mul]
    change strength^2*L⁻¹*w^(k₀*2) = strength^2*w^(2*k₀)/L
    rw [Nat.mul_comm k₀ 2,div_eq_mul_inv]
    generalize w^(2*k₀) = R
    ring
  let p := max (8+j) (2*k₀)
  have hBound (k : ℕ) (hk : k ≤ p) : w^k/L ≤ w^p/L :=
    div_le_div_of_nonneg_right (pow_le_pow_right₀ hw hk) hL₀.le
  have h₀ : L⁻¹ ≤ w^p/L := by
    rw [← one_div]
    exact div_le_div_of_nonneg_right (one_le_pow₀ hw) hL₀.le
  have hEarly : (1+H)^8*profile ≤ (Z^8*A)*(w^p/L) := by
    change profile ≤ A*w^j/L at hProfile
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hW 8) hProfile hp (by positivity)).trans ?_
    rw [mul_pow,show Z^8*w^8*(A*w^j/L) = (Z^8*A)*(w^(8+j)/L) by rw [pow_add]; ring]
    exact mul_le_mul_of_nonneg_left (hBound _ (le_max_left _ _)) (by positivity)
  have hLate : strength^2*w^(2*k₀)/L ≤ strength^2*(w^p/L) := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hBound _ (le_max_right _ _)) (sq_nonneg _)
  rw [hExp,hT]
  calc
    _ ≤ B*((Z^8*A)*(w^p/L)+w^p/L)+N*C*(strength^2*(w^p/L)+w^p/L) :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add hEarly h₀) hB)
        (mul_le_mul_of_nonneg_left (add_le_add hLate h₀) (mul_nonneg hN hC))
    _ = _ := by
      change _ = D*w^p/L
      rw [mul_div_assoc]
      dsimp only [D]
      generalize w^p/L = T
      ring

set_option maxHeartbeats 1900000 in
theorem eventually_physicalPointMean_of_clock_bounds
    {I : Type*} {l : Filter I} {Ω : I → Type*} [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) (L z r θ profile : I → ℝ)
    (hL : Tendsto L l atTop) (hz : Tendsto z l (𝓝[>] (0:ℝ)))
    (hr : ∀ i, 0 < r i) (hθ : ∀ i, 0 < θ i)
    {strength A B C γ N F : ℝ} (hstrength : 0 < strength) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hC : 0 ≤ C) (hγ : 0 < γ) (hN : 0 ≤ N) (hF : 0 ≤ F) {k₀ j : ℕ} (hk₀ : 1 ≤ k₀)
    (hScale : ∀ᶠ i in l, roughThreshold strength (L i) k₀ ≤ z i)
    (hProfile : ∀ᶠ i in l, 0 ≤ profile i ∧ profile i ≤ A*(1+Real.log (L i))^j/(L i))
    (U V : ∀ i, Ω i → UnitTorusOperator) :
    let M (W : ∀ i, Ω i → UnitTorusOperator) (i : I) (x y : UnitTorus) :=
      ∫ ω, (r i)^6*(physicalHeatSmoothedKernel (hθ i) (W i ω) (x,y)).re ∂(μ i)
    let w (i : I) (x y : UnitTorus) := (1+dist x y/r i)^16
    (∀ᶠ i in l, ∀ x y, let H := (2/γ)*Real.log (L i);
      w i x y*|M U i x y| ≤ B*((1+H)^8*profile i+Real.exp (-(γ/2)*H))) →
    (∀ᶠ i in l, ∀ x y, |M V i x y-M U i x y| ≤
      N*C*((roughThreshold strength (L i) k₀)^2+(L i)⁻¹)) →
    ∀ᶠ i in l, ∀ x y, dist x y/r i ≤ F*(1+|Real.log (z i)|) →
      |∫ ω, (r i)^6*w i x y*(physicalHeatSmoothedKernel (hθ i) (V i ω) (x,y)).re ∂(μ i)| ≤ z i/4 := by
  intro M w hEarly hLate
  obtain ⟨D,hD,hBudget⟩ := exists_physicalPointMean_clockBudget hstrength hA hB hC hγ hN k₀ j
  have hSmall := eventually_physicalPointMean_log_le_threshold hstrength hF hD hk₀ L z hL hz hScale (max (8+j) (2*k₀))
  filter_upwards [hSmall,hEarly,hLate,hProfile,hL.eventually_ge_atTop (1:ℝ)] with i hi hiE hiL hiP hL'
  intro x y hSep
  have hd : 0 ≤ dist x y/r i := div_nonneg dist_nonneg (hr i).le
  have hw : 1 ≤ w i x y := one_le_pow₀ (le_add_of_nonneg_right hd)
  let H := (2/γ)*Real.log (L i)
  let X := B*((1+H)^8*profile i+Real.exp (-(γ/2)*H))
  let Y := N*C*((roughThreshold strength (L i) k₀)^2+(L i)⁻¹)
  have hH₀ : 0 ≤ H := (hBudget hL' hiP.1 hiP.2).1
  have hX : 0 ≤ X := by
    dsimp only [X]
    exact mul_nonneg hB (add_nonneg (mul_nonneg (pow_nonneg (by positivity) _) hiP.1) (Real.exp_nonneg _))
  have hEq : (∫ ω, (r i)^6*w i x y*(physicalHeatSmoothedKernel (hθ i) (V i ω) (x,y)).re ∂(μ i)) =
      w i x y*M V i x y := by
    dsimp only [M]
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun _ ↦ by ac_rfl
  rw [hEq,abs_mul,abs_of_nonneg (zero_le_one.trans hw)]
  have hAbs : |M V i x y| ≤ |M U i x y|+|M V i x y-M U i x y| := by
    refine (le_of_eq ?_).trans (abs_add _ _)
    congr 1
    ring
  calc
    _ ≤ w i x y*|M U i x y|+w i x y*|M V i x y-M U i x y| := by
      exact (mul_le_mul_of_nonneg_left hAbs (zero_le_one.trans hw)).trans_eq (mul_add _ _ _)
    _ ≤ X+w i x y*Y := add_le_add (hiE x y) (mul_le_mul_of_nonneg_left (hiL x y) (zero_le_one.trans hw))
    _ ≤ w i x y*(X+Y) := by
      rw [mul_add]
      exact add_le_add_right (le_mul_of_one_le_left hX hw) _
    _ ≤ w i x y*(D*(1+Real.log (L i))^(max (8+j) (2*k₀))/(L i)) :=
      mul_le_mul_of_nonneg_left (hBudget hL' hiP.1 hiP.2).2 (zero_le_one.trans hw)
    _ ≤ _ := hi hd hSep

end FixedMass
