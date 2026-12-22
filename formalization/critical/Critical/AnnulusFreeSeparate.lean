import Critical.AnnulusFreeColor

/-! A decoupled estimate for rows with possibly overlapping dependence
sets. A nonzero edge may only connect disjoint sets of boxes. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory ProbabilityTheory
open scoped ENNReal
set_option maxHeartbeats 470000

variable {Ω ι κ ζ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : ι → Ω → ℝ} {G : κ → Ω → ℝ} {B C D : ℝ} {K : ℕ}
  {s : Finset ι} {t : Finset κ} {u : ι → Finset ζ} {v : κ → Finset ζ}

theorem measurable_array (s : Finset ι) (t : Finset κ) (a : ι → κ → ℝ)
    (hf : ∀ i, Measurable (F i)) (hg : ∀ j, Measurable (G j)) :
    Measurable (array s t a F G) := by
  unfold array
  fun_prop

theorem finite_sum (s : Finset ι) (Y : ι → Ω → ℝ) (L : ℝ)
    (hm : ∀ i ∈ s, Measurable (Y i))
    (h : ∀ i ∈ s, eLpNorm (Y i) 128 μ ≤ ENNReal.ofReal L) :
    eLpNorm (∑ i ∈ s, Y i) 128 μ ≤ (s.card:ℝ≥0∞) * ENNReal.ofReal L := by
  refine (eLpNorm_sum_le (fun i hi => (hm i hi).aestronglyMeasurable) (by norm_num)).trans ?_
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum h

omit [MeasurableSpace Ω] in
theorem adjusted_square (a : ι → κ → ℝ)
    (hu : ∀ i ∈ s, (u i).card ≤ K) (hv : ∀ j ∈ t, (v j).card ≤ K)
    (h : (∑ i ∈ s, ∑ j ∈ t, a i j ^ 2) ≤ D ^ 2)
    {s' : Finset ι} {t' : Finset κ} (hs : s' ⊆ s) (ht : t' ⊆ t) :
    (∑ i ∈ s', ∑ j ∈ t', adjusted u v a i j ^ 2) ≤ ((2:ℝ)^(K+K)*D)^2 := by
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hs
    (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i hi
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => sq_nonneg _)) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro j hj
  rw [adjusted,toll,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.add_le_add (hu i hi) (hv j hj))) _) (sq_nonneg _)

theorem separated_bound (hf : Centered μ F B) (hg : Centered μ G C)
    (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (a : ι → κ → ℝ)
    (hu : ∀ i ∈ s, (u i).card ≤ K) (hv : ∀ j ∈ t, (v j).card ≤ K)
    (ha : (∑ i ∈ s, ∑ j ∈ t, a i j ^ 2) ≤ D ^ 2)
    (he : ∀ i ∈ s, ∀ j ∈ t, a i j ≠ 0 → Disjoint (u i) (v j))
    (hi : ∀ s' ⊆ s, ∀ t' ⊆ t, (∀ i ∈ s', ∀ j ∈ t', Disjoint (u i) (v j)) →
      iIndepFun (both s' t' F G) μ) :
    eLpNorm (array s t a F G) 128 μ ≤ ENNReal.ofReal (254*B*C*(2^(K+K)*D)) := by
  classical
  let p := s.biUnion u ∪ t.biUnion v
  have hp : ∀ i ∈ s, u i ⊆ p := fun i h => Finset.Subset.trans
    (Finset.subset_biUnion_of_mem u h) Finset.subset_union_left
  have hq : ∀ j ∈ t, v j ⊆ p := fun j h => Finset.Subset.trans
    (Finset.subset_biUnion_of_mem v h) Finset.subset_union_right
  let Z := fun A => array (red s u A) (blue t v A) (adjusted u v a) F G
  let L : ℝ := 254*B*C*(2^(K+K)*D)
  have he' : (∑ A ∈ p.powerset, Z A) = (p.powerset.card:ℝ) • array s t a F G :=
    recover s t u v a F G hp hq he
  have ht (A : Finset ζ) (_ : A ∈ p.powerset) :
      eLpNorm (Z A) 128 μ ≤ ENNReal.ofReal L := by
    have hr : red s u A ⊆ s := Finset.filter_subset _ _
    have hl : blue t v A ⊆ t := Finset.filter_subset _ _
    refine array_bound hf hg hb hc (mul_nonneg (by positivity) hd) _ (hi _ hr _ hl ?_)
      (adjusted_square a hu hv ha hr hl)
    intro i hi' j hj'
    exact Disjoint.mono_left (Finset.mem_filter.mp hi').2 (Finset.mem_filter.mp hj').2.symm
  have ht' := finite_sum p.powerset Z L
    (fun _ _ => measurable_array _ _ _ hf.measured hg.measured) ht
  have hpos : 0 < (p.powerset.card:ℝ) := by rw [Finset.card_powerset];positivity
  rw [he',eLpNorm_const_smul,← ofReal_norm_eq_enorm,Real.norm_eq_abs,abs_of_pos hpos,
    ENNReal.ofReal_natCast] at ht'
  exact (ENNReal.mul_le_mul_left (a := (p.powerset.card:ℝ≥0∞))
    (by exact_mod_cast (ne_of_gt hpos)) (ENNReal.natCast_ne_top _)).mp ht'

end Critical.Tangent.FreeSum
