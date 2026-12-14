import FixedMass.RareMarkedAddedProduct
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Normed

/-! The cell Cauchy-Schwarz bound and geometric summation for the
later marked screening additions. -/

open Filter Function MeasureTheory Metric PAM4D Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem rare_cell_integral_abs_mul_le (E : Set (Coordinates 4)) (u v : EuclideanRealL2) :
    (∫ x in E, |u x*v x|) ≤ Real.sqrt (∫ x in E,(u x)^2)*Real.sqrt (∫ x in E,(v x)^2) := by
  let ν := (volume : Measure (Coordinates 4)).restrict E
  have hu : MemLp (⇑u) 2 ν := (Lp.memLp u).restrict E
  have hv : MemLp (⇑v) 2 ν := (Lp.memLp v).restrict E
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := ν) Real.HolderConjugate.two_two
    (by simpa only [ENNReal.ofReal_ofNat] using hu) (by simpa only [ENNReal.ofReal_ofNat] using hv)
  simpa only [abs_mul,Real.norm_eq_abs,Real.rpow_two,sq_abs,Real.sqrt_eq_rpow] using h

theorem rareCell_integral_mul_on_finite_cover_le {I : Type*} [Fintype I]
    (E : Set (Coordinates 4)) (hE : MeasurableSet E)
    (Q : I → Set (Coordinates 4)) (hQ : ∀ i, MeasurableSet (Q i)) (hCover : E ⊆ ⋃ i, Q i)
    (u v : EuclideanRealL2) :
    |∫ x in E, u x*v x| ≤
      ∑ i, Real.sqrt (∫ x in Q i,(u x)^2)*Real.sqrt (∫ x in Q i,(v x)^2) := by
  have hI : Integrable (fun x => u x*v x) := (Lp.memLp u).integrable_mul (Lp.memLp v)
  let f (x : Coordinates 4) := |u x*v x|
  have hf : Integrable f := hI.abs
  have hf₀ (x : Coordinates 4) : 0 ≤ f x := abs_nonneg _
  have hSet : (∫ x in E, f x) ≤ ∑ i, ∫ x in Q i,f x := by
    have hSum : (∑ i,∫ x in Q i,f x) = ∫ x,∑ i,(Q i).indicator f x := by
      rw [integral_finset_sum _ (fun i _ => hf.indicator (hQ i))]
      exact Finset.sum_congr rfl fun i _ => (integral_indicator (hQ i)).symm
    rw [← integral_indicator hE,hSum]
    refine integral_mono (hf.indicator hE) (integrable_finset_sum _ (fun i _ => hf.indicator (hQ i))) ?_
    intro x
    by_cases hx : x ∈ E
    · obtain ⟨i,hi⟩ := mem_iUnion.mp (hCover hx)
      rw [indicator_of_mem hx]
      refine (show f x = (Q i).indicator f x from (indicator_of_mem hi _).symm).le.trans ?_
      exact Finset.single_le_sum (f := fun j => (Q j).indicator f x)
        (fun j _ => indicator_nonneg (fun _ _ => hf₀ _) _) (Finset.mem_univ i)
    · rw [indicator_of_not_mem hx]
      exact Finset.sum_nonneg fun i _ => indicator_nonneg (fun _ _ => hf₀ _) _
  refine (show |∫ x in E,u x*v x| ≤ ∫ x in E,f x by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (μ := volume.restrict E) (fun x => u x*v x)).trans (hSet.trans ?_)
  exact Finset.sum_le_sum fun i _ => rare_cell_integral_abs_mul_le (Q i) u v

theorem rareMarked_added_cell_bound {I : Type*} [Fintype I]
    (A : Set (Coordinates 4)) {η B ω : ℝ} (hη : 0 < η)
    (Q : I → Set (Coordinates 4)) (hQ : ∀ i, MeasurableSet (Q i))
    (hCover : rareAddedRegion A (2*B*η) ⊆ ⋃ i, Q i)
    (u v : EuclideanRealL2) (C D : I → ℝ)
    (hC : ∀ i, 0 ≤ C i) (hD : ∀ i, 0 ≤ D i)
    (hu : ∀ i, Real.sqrt (∫ x in Q i,(u x)^2) ≤ C i * η^2)
    (hv : ∀ i, Real.sqrt (∫ x in Q i,(v x)^2) ≤ D i * η^ω) :
    |∫ x,rareAddedPotential A η B x*(u x*v x)| ≤ 2*η^ω*(∑ i,C i*D i) := by
  let E := rareAddedRegion A (2*B*η)
  have hE := rareAddedRegion_measurable A (2*B*η)
  have hIntegral : (∫ x,rareAddedPotential A η B x*(u x*v x)) =
      2*η⁻¹ ^ (2 : ℕ)*(∫ x in E,u x*v x) := by
    rw [← integral_const_mul, ← integral_indicator hE]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change rareAddedPotential A η B x*(u x*v x) =
      E.indicator (fun z => 2*η⁻¹ ^ (2 : ℕ)*(u z*v z)) x
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx,rareAddedPotential,indicator_of_mem hx]
    · rw [indicator_of_not_mem hx,rareAddedPotential,indicator_of_not_mem hx,zero_mul]
  rw [hIntegral,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*η⁻¹ ^ (2 : ℕ))]
  refine (mul_le_mul_of_nonneg_left (rareCell_integral_mul_on_finite_cover_le E hE Q hQ hCover u v)
    (by positivity)).trans ?_
  have hBound i := mul_le_mul (hu i) (hv i) (Real.sqrt_nonneg _)
    (mul_nonneg (hC i) (sq_nonneg η))
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hBound i) (by positivity)).trans_eq ?_
  have hηPow : η⁻¹ ^ (2 : ℕ)*η^2 = 1 := by rw [← mul_pow,inv_mul_cancel₀ hη.ne',one_pow]
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = (η⁻¹ ^ (2 : ℕ)*η^2) * (2*η^ω*(C i*D i)) := by ring
    _ = _ := by rw [hηPow,one_mul]

theorem rareAdded_geometric_tail_bound (a : ℕ → ℕ × ℕ → ℝ) {C ρ : ℝ}
    (hC : 0 ≤ C) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hA : ∀ᶠ p in rareIteratedLimit, ∀ i < p.1, ‖a i p‖ ≤ C*ρ^i) :
    let tail (i : ℕ) := C*ρ^i/(1-ρ)
    Tendsto tail atTop (𝓝 0) ∧ ∀ j₀, ∀ᶠ p in rareIteratedLimit,
      ‖∑ i ∈ Finset.Ico j₀ p.1, a i p‖ ≤ tail j₀ := by
  intro tail
  have hsum : Summable (fun i : ℕ => C*ρ^i) :=
    (summable_geometric_of_lt_one hρ₀ hρ₁).mul_left C
  have hLim : Tendsto tail atTop (𝓝 0) := by
    simpa only [mul_zero,zero_div] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ₁).const_mul C).div_const (1-ρ)
  refine ⟨hLim,fun j₀ => hA.mono fun p hp => ?_⟩
  have hS (i : ℕ) : 0 ≤ C*ρ^i := mul_nonneg hC (pow_nonneg hρ₀ _)
  have hT : (∑' i : ℕ, C*ρ^(i+j₀)) = tail j₀ := by
    simp_rw [pow_add]
    rw [tsum_mul_left,tsum_mul_right,tsum_geometric_of_lt_one hρ₀ hρ₁]
    change C*((1-ρ)⁻¹*ρ^j₀) = C*ρ^j₀/(1-ρ)
    rw [div_eq_mul_inv]
    ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi => hp i (Finset.mem_Ico.mp hi).2).trans ?_)
  rw [Finset.sum_Ico_eq_sum_range]
  have hShift : Summable (fun i : ℕ => C*ρ^(i+j₀)) := hsum.comp_injective
    (fun _ _ h => Nat.add_right_cancel h)
  have hBound := hShift.sum_le_tsum (Finset.range (p.1-j₀)) (fun i _ => hS (i+j₀))
  rw [hT] at hBound
  simpa only [add_comm j₀] using hBound

theorem tendsto_rare_added_sum_of_geometric_bound (a : ℕ → ℕ × ℕ → ℝ) (b : ℕ → ℝ) {C ρ : ℝ}
    (hC : 0 ≤ C) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hPoint : ∀ i, Tendsto (a i) rareIteratedLimit (𝓝 (b i)))
    (hA : ∀ᶠ p in rareIteratedLimit, ∀ i < p.1, ‖a i p‖ ≤ C*ρ^i) :
    Summable b ∧ Tendsto (fun p : ℕ × ℕ => ∑ i ∈ Finset.range p.1,a i p)
      rareIteratedLimit (𝓝 (∑'i,b i)) := by
  have hLe (i : ℕ) : ‖b i‖ ≤ C*ρ^i := by
    have hI : ∀ᶠ p : ℕ × ℕ in rareIteratedLimit, i < p.1 :=
      Filter.eventually_curry_iff.2 ((eventually_gt_atTop i).mono fun _ hj => .of_forall fun _ => hj)
    apply le_of_tendsto (hPoint i).norm
    filter_upwards [hA,hI] with p hp hi
    exact hp i hi
  have hS : Summable b := Summable.of_norm_bounded _ ((summable_geometric_of_lt_one hρ₀ hρ₁).mul_left C) hLe
  obtain ⟨hTail₀,hTail⟩ := rareAdded_geometric_tail_bound a hC hρ₀ hρ₁ hA
  refine ⟨hS,tendsto_rare_added_sum a b _ hS hPoint hTail₀ ?_⟩
  intro j₀ ε hε
  exact (hTail j₀).mono fun _ h => h.trans (le_add_of_nonneg_right hε.le)

end FixedMass
