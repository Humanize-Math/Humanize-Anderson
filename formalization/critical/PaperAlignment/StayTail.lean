import PaperAlignment.StayJet
import Critical.StayWaves

/-! Spectral first contact for C¹⁶ tests. The proof of PhysicalStay, StayModes
and StayWaves uses only the squared tail divided by g^(5/4). A cutoff at
1+|k|² = g⁻¹ now gives the tail O(g³), whose square is bounded by g^(7/4)
times the squared test norm. The correctors, their moments and the
small-coupling budget are unchanged. -/
noncomputable section
namespace Critical.Trajectory.FirstContact
open PAM4D FixedMass MeasureTheory Modes Filter Topology Stay
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
open private weighted_squares from Critical.PhysicalStay

variable {Y : Type*} [MeasurableSpace Y]
    {Q : ProbabilityMeasure Y} {R : Y → UnitTorusOperator} {f : UnitTorusL2}

def weight_three (f : UnitTorusL2) := ∑' k : Grid 4, (1 + frequency k) ^ (3 : ℕ) * ‖coeff f k‖

theorem coeff_sum_three (hf : StayProbe f) (J : Finset (Grid 4)) :
    (∑ k : J, ‖coeff f k‖) ≤ weight_three f := by
  rw [Finset.sum_coe_sort J (fun k => ‖coeff f k‖)]
  have hp (k : Grid 4) : 0 ≤ frequency k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine (Finset.sum_le_sum fun k _ => ?_).trans (hf.2.sum_le_tsum J (fun k _ => by have := hp k; positivity))
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by linarith [hp k]))

theorem fourier_tail_three (hf : StayProbe f) (J : Finset (Grid 4)) {T : ℝ} (hT : 0 < T)
    (hJ : ∀ k ∉ J, T ≤ 1 + frequency k) :
    ‖f - ∑ k : J, coeff f k • torusOperatorMode 1 k‖ ≤ weight_three f/T^3 := by
  rw [Finset.sum_coe_sort J (fun k => coeff f k • torusOperatorMode 1 k)]
  let b (k : Grid 4) := coeff f k • torusOperatorMode 1 k
  let c (k : Grid 4) := if k ∈ J then b k else 0
  have hc : HasSum c (∑ k ∈ J, b k) := by
    have hh : HasSum c (∑ k ∈ J, c k) :=
      hasSum_sum_of_ne_finset_zero fun k hk => if_neg hk
    simpa only [Finset.sum_congr (s₁ := J) (s₂ := J) (f := c) (g := b) rfl
      (fun k hk => if_pos hk)] using hh
  have hb : HasSum b f := by
    simpa only [b,coeff,torusOperatorFourierBasis_apply]
      using (torusOperatorFourierBasis 1).hasSum_repr f
  apply (hb.sub hc).norm_le_of_bounded (hf.2.hasSum.div_const (T^3))
  intro k
  change ‖b k - c k‖ ≤ (1 + frequency k)^3 * ‖coeff f k‖ / T^3
  by_cases hk : k ∈ J
  · rw [show c k = b k from if_pos hk,sub_self,norm_zero]
    have hn : 0 ≤ frequency k := Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity
  · rw [show c k = 0 from if_neg hk,sub_zero]
    unfold b
    rw [norm_smul,(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one,
      le_div_iff₀ (by positivity),mul_comm]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hT.le (hJ _ hk) 3) (norm_nonneg _)

/-- Individual wave estimates give a single pair of error bounds for f.
The frequency-dependent shifts ωₖ need only obey a common lower bound. -/
theorem ResidualData.fourier_three (hf : StayProbe f) (J : Finset (Grid 4))
    {S η G T E D : ℝ} {ω : J → ℝ} {X : UnitTorusL2} {p r : J → UnitTorusL2}
    (v : HilbertBasis ℕ ℂ UnitTorusL2) (e : ℕ → ℝ)
    (hT : 0 < T) (hJ : ∀ k ∉ J, T ≤ 1 + frequency k)
    (hg : ∀ k, 2*G ≤ |ω k|)
    (hE : 2*(weight_three f/T^3)^2 +
      2*(weight_three f * ∑ k : J, ‖coeff f k‖*‖torusOperatorMode 1 k - p k‖^2) ≤ E)
    (hD : weight_three f * (∑ k : J, ‖coeff f k‖*‖r k‖^2) ≤ D)
    (hres : ∀ k j, ((e j : ℂ) - (ω k : ℂ))*⟪v j,p k⟫_ℂ = ⟪v j,r k⟫_ℂ)
    (hX : ∀ j, ((e j : ℂ) - ((S*η : ℝ) : ℂ)*Complex.I)*⟪v j,X⟫_ℂ =
      (S : ℂ)*⟪v j,f⟫_ℂ) :
    ResidualData S η G f ⟪f,X⟫_ℂ E D := by
  let a (k : J) := coeff f k
  let u (k : J) := torusOperatorMode 1 k - p k
  right
  refine ⟨v,e,X,J,inferInstance,a,ω,p,r,rfl,hg,?_,?_,hres,hX⟩
  · have hs : ‖∑ k, a k • u k‖^2 ≤ weight_three f * ∑ k, ‖a k‖*‖u k‖^2 := by
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
      simp_rw [norm_smul]
      exact (weighted_squares a (fun k => ‖u k‖)).trans
        (mul_le_mul_of_nonneg_right (coeff_sum_three hf J) (by positivity))
    have ht := fourier_tail_three hf J hT hJ
    have he : f - ∑ k, a k • p k =
        (f - ∑ k, a k • torusOperatorMode 1 k) + ∑ k, a k • u k := by
      simp only [u,smul_sub,Finset.sum_sub_distrib]
      abel
    rw [he]
    refine le_trans ?_ hE
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    have hb (x y : ℝ) : (x+y)^2 ≤ 2*x^2 + 2*y^2 := by nlinarith only [sq_nonneg (x-y)]
    exact (hb _ _).trans (add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht 2) (by norm_num))
      (mul_le_mul_of_nonneg_left hs (by norm_num)))
  · exact (mul_le_mul_of_nonneg_right (coeff_sum_three hf J) (by positivity)).trans hD


/-- Uniform second moments for each wave suffice. This summation
does not require any independence between different frequencies. -/
theorem wave_average_three (Q : ProbabilityMeasure Y) (B : Set Y) (hf : StayProbe f)
    (J : Finset (Grid 4)) (F : J → Y → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hi : ∀ k, IntegrableOn (F k) Bᶜ (Q : Measure Y) ∧
      (∫ y in Bᶜ, F k y ∂(Q : Measure Y)) ≤ C) :
    IntegrableOn (fun y => weight_three f * ∑ k : J, ‖coeff f k‖ * F k y) Bᶜ (Q : Measure Y) ∧
    (∫ y in Bᶜ, weight_three f * ∑ k : J, ‖coeff f k‖ * F k y ∂(Q : Measure Y)) ≤ weight_three f^2*C := by
  have hw : 0 ≤ weight_three f := le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (coeff_sum_three hf J)
  have ih (k : J) (_ : k ∈ Finset.univ) :
      Integrable (fun y => ‖coeff f k‖ * F k y) ((Q : Measure Y).restrict Bᶜ) :=
    (hi k).1.const_mul _
  refine ⟨(integrable_finset_sum _ ih).const_mul _,?_⟩
  rw [integral_const_mul,integral_finset_sum _ ih,sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hw
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (coeff_sum_three hf J) hC)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hi k).2 (norm_nonneg _)

/-- First-contact input from the individual two-corrector estimates.
The frame may vary with the sample. No measurability of its eigenvectors
is needed for this implication. -/
theorem ResidualExit.of_waves_three (hf : StayProbe f) (J : Finset (Grid 4))
    {S η G T C₁ C₂ δ : ℝ} {Z : Y → ℂ} {B : Set Y} (p r : Y → J → UnitTorusL2)
    (hS : 0 < S) (hη : 0 < η) (hG : 0 < G)
    (hT : 0 < T) (hJ : ∀ k ∉ J, T ≤ 1 + frequency k) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hB : MeasurableSet B) (hZ : AEMeasurable Z (Q : Measure Y))
    (hE : ∀ k : J, IntegrableOn (fun y => ‖torusOperatorMode 1 k - p y k‖^2) Bᶜ (Q : Measure Y) ∧
      (∫ y in Bᶜ, ‖torusOperatorMode 1 k - p y k‖^2 ∂(Q : Measure Y)) ≤ C₁)
    (hD : ∀ k : J, IntegrableOn (fun y => ‖r y k‖^2) Bᶜ (Q : Measure Y) ∧
      (∫ y in Bᶜ, ‖r y k‖^2 ∂(Q : Measure Y)) ≤ C₂)
    (hr : ∀ᵐ y ∂(Q : Measure Y), (y ∈ B → Z y = 0) ∧
      (y ∉ B → ∃ (v : HilbertBasis ℕ ℂ UnitTorusL2) (e : ℕ → ℝ) (X : UnitTorusL2) (ω : J → ℝ),
        Z y = ⟪f,X⟫_ℂ ∧ (∀ k, 2*G ≤ |ω k|) ∧
        (∀ k j, ((e j : ℂ) - (ω k : ℂ))*⟪v j,p y k⟫_ℂ = ⟪v j,r y k⟫_ℂ) ∧
        ∀ j, ((e j : ℂ) - ((S*η : ℝ) : ℂ)*Complex.I)*⟪v j,X⟫_ℂ = (S : ℂ)*⟪v j,f⟫_ℂ))
    (hc : |M Q (realEntry R f) - M Q Z| + (Q : Measure Y).real B +
      ((2*(2*(weight_three f/T^3)^2 + 2*(weight_three f^2*C₁)) +
       2*(weight_three f^2*C₂)/G^2)/η + S/G*‖f‖^2) < δ) :
    ResidualExit Q R f δ := by
  let A (y : Y) := weight_three f * ∑ k : J, ‖coeff f k‖*‖torusOperatorMode 1 k - p y k‖^2
  let E (y : Y) := 2*(weight_three f/T^3)^2 + 2*A y
  let D (y : Y) := weight_three f * ∑ k : J, ‖coeff f k‖*‖r y k‖^2
  obtain ⟨iA,bA⟩ := wave_average_three Q B hf J
    (fun k y => ‖torusOperatorMode 1 k - p y k‖^2) hC₁ hE
  obtain ⟨iD,bD⟩ := wave_average_three Q B hf J (fun k y => ‖r y k‖^2) hC₂ hD
  change Integrable A ((Q : Measure Y).restrict Bᶜ) at iA
  have bE : (∫ y in Bᶜ, E y ∂(Q : Measure Y)) ≤ 2*(weight_three f/T^3)^2 + 2*(weight_three f^2*C₁) := by
    unfold E
    rw [integral_add (integrable_const _) (iA.const_mul _),setIntegral_const,
      smul_eq_mul,integral_const_mul]
    exact add_le_add (mul_le_of_le_one_left (by positivity) measureReal_le_one)
      (mul_le_mul_of_nonneg_left bA (by norm_num : (0 : ℝ) ≤ 2))
  refine ⟨S,η,G,Z,B,E,D,hS,hη,hG,hB,hZ,(integrable_const _).add (iA.const_mul _),iD,?_,?_⟩
  · filter_upwards [hr] with y hy
    refine ⟨hy.1,fun h => ?_⟩
    obtain ⟨v,e,X,ω,hz,hg,hres,hX⟩ := hy.2 h
    rw [hz]
    exact ResidualData.fourier_three hf J v e hT hJ hg le_rfl le_rfl hres hX
  · refine lt_of_le_of_lt ?_ hc
    change (∫ y in Bᶜ, D y ∂(Q : Measure Y)) ≤ weight_three f^2*C₂ at bD
    gcongr


section
variable {Ω : Type*} [MeasurableSpace Ω] (d : Modes.Sample Ω)
/-- The measured entry of the effective operator is taken under
positive damping. The only probabilistic comparison left here is
between the real law and that specific damped entry. -/
theorem contactExit_three {Q : ProbabilityMeasure Ω} {R : Ω → UnitTorusOperator}
    {f : UnitTorusL2} (hf : StayProbe f) (J : Finset (Grid 4))
    {S η G T C₁ C₂ δ : ℝ} (p : Ω → J → UnitTorusDomain) (ω : Ω → J → ℝ)
    (hS : 0 < S) (hη : 0 < η) (hG : 0 < G)
    (hT : 0 < T) (hJ : ∀ k ∉ J, T ≤ 1 + frequency k) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hg : ∀ᵐ x ∂(Q : Measure Ω), ∀ k, 2*G ≤ |ω x k|)
    (hE : ∀ k : J, Integrable (fun x => ‖torusOperatorMode 1 k - (p x k:UnitTorusL2)‖^2)
      (Q : Measure Ω) ∧ (∫ x, ‖torusOperatorMode 1 k - (p x k:UnitTorusL2)‖^2 ∂(Q : Measure Ω)) ≤ C₁)
    (hD : ∀ k : J, Integrable (fun x => ‖waveError d S x (p x k) (ω x k)‖^2)
      (Q : Measure Ω) ∧ (∫ x, ‖waveError d S x (p x k) (ω x k)‖^2 ∂(Q : Measure Ω)) ≤ C₂)
    (hc : |M Q (realEntry R f) - M Q (contactEntry d η f)| +
      ((2*(2*(weight_three f/T^3)^2 + 2*(weight_three f^2*C₁)) +
       2*(weight_three f^2*C₂)/G^2)/η + S/G*‖f‖^2) < δ) :
    ResidualExit Q R f δ := by
  refine ResidualExit.of_waves_three hf J (fun x k => (p x k:UnitTorusL2))
    (fun x k => waveError d S x (p x k) (ω x k)) hS hη hG hT hJ hC₁ hC₂
    MeasurableSet.empty (contactMeasurable d η f).aemeasurable ?_ ?_ ?_ ?_
  · simpa only [Set.compl_empty,setIntegral_univ,integrableOn_univ] using hE
  · simpa only [Set.compl_empty,setIntegral_univ,integrableOn_univ] using hD
  · filter_upwards [hg] with x hx
    exact ⟨fun h => h.elim,fun _ => ⟨d.basis x,fun j => S*d.energy x j,
      d.atDamping η x f,ω x,rfl,hx,fun k j => waveMode d S x j _ _,
      fun j => solutionMode d S x j hη f⟩⟩
  · simpa only [measureReal_empty,add_zero] using hc
end

variable {g K : ℝ}
def contactCost_three (f : UnitTorusL2) (K : ℝ) :=
  K + (2*(weight_three f)^2 + 8*(weight_three f)^2*K) + (weight_three f)^2*errorCost K

theorem interior_small_three (hf : StayProbe f) (hK : 0 ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ {d : Modes.Sample Y} {R : Y → UnitTorusOperator},
      Interior Q d R f g K → ResidualExit Q R f δ := by
  have hc : 0 ≤ errorCost K := by unfold errorCost; positivity
  filter_upwards [stay_rate f (contactCost_three f K) hδ,self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with g hs hg hu
  change 0 < g at hg
  intro d R p
  let c (x : Y) (j : p.J) := (p.waves j).c x
  have hp := Real.rpow_pos_of_pos hg (5/4:ℝ)
  refine contactExit_three d hf p.J (fun x j => (c x j).p) (fun x j => (c x j).ω) p.pos hp
    (sq_pos_of_pos hg) (inv_pos.mpr hg) p.high
    (by positivity : 0 ≤ 4*K*g^(7/4:ℝ)) (by positivity : 0 ≤ errorCost K*g^(43/8:ℝ)) ?_ ?_ ?_ ?_
  · exact ae_all_iff.mpr fun j => (p.waves j).mean.mono fun x hx => (c x j).omega_lower hx
  · exact fun j => ⟨(p.waves j).near.integrable,(p.waves j).near.bound⟩
  · exact fun j => ⟨((p.waves j).error hg).integrable,((p.waves j).error hg).bound⟩
  · have hh : K ≤ contactCost_three f K := by
      unfold contactCost_three
      exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    refine lt_of_le_of_lt (add_le_add (p.lift.trans
      (mul_le_mul_of_nonneg_right hh (by positivity))) le_rfl) (hs _ _ _ p.small ?_ ?_)
    · have h₀ : (weight_three f/(g⁻¹)^3)^2 ≤ (weight_three f)^2*g^(7/4:ℝ) := by
        rw [inv_pow,div_inv_eq_mul,mul_pow,← pow_mul,← Real.rpow_natCast g (3*2)]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hg hu.le (by norm_num))
          (sq_nonneg _)
      unfold contactCost_three
      linarith only [h₀,mul_nonneg hK (Real.rpow_pos_of_pos hg (7/4:ℝ)).le,
        mul_nonneg (mul_nonneg (sq_nonneg (weight_three f)) hc) (Real.rpow_pos_of_pos hg (7/4:ℝ)).le]
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

end Critical.Trajectory.FirstContact
