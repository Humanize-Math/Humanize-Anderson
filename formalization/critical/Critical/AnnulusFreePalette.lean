import Critical.AnnulusFreeSeparate

/-! Single sums and two-index sums with a finite dependency coloring. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory ProbabilityTheory
open scoped ENNReal
set_option maxHeartbeats 510000

variable {Ω ι κ ζ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : ι → Ω → ℝ} {G : κ → Ω → ℝ} {B C D : ℝ} {K : ℕ}
  {s : Finset ι} {t : Finset κ} {u : ι → Finset ζ} {v : κ → Finset ζ}

theorem one_sum (hf : Centered μ F B) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (a : ι → ℝ) (ha : (∑ i ∈ s, a i^2) ≤ D^2)
    (hi : iIndepFun (fun i : s => F i.1) μ) :
    eLpNorm (linear s a F) 128 μ ≤ ENNReal.ofReal (16*B*D) := by
  refine (ENNReal.le_ofReal_iff_toReal_le (mem_linear s a hf.mem).2.ne (by positivity)).mpr ?_
  have he : linear s a F = linear Finset.univ (fun i : s => a i.1) (fun i : s => F i.1) :=
    funext fun z => (Finset.sum_coe_sort s (fun i => a i * F i z)).symm
  change cost μ (linear s a F) ≤ _
  rw [he]
  refine (sq_le_sq₀ (cost_nn _ _) (by positivity)).mp ?_
  refine (linear_bound _ _ hi (fun _ => hf.measured _) (fun _ => hf.mem _)
    (fun _ => hf.mean _)).trans ?_
  rw [mul_pow,mul_pow, mul_assoc ((16:ℝ)^2)]
  refine mul_le_mul (by norm_num : (254:ℝ) ≤ 16^2) ?_
    (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (sq_nonneg (16:ℝ))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (sq_nonneg _))
  rw [← Finset.sum_coe_sort s,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (cost_nn _ _) (hf.bound i) _)
      (sq_nonneg _)).trans_eq (mul_comm _ _)

theorem norm_sum {α : Type*} [Fintype α] (Y : α → Ω → ℝ)
    (hm : ∀ i, Measurable (Y i)) (hh : ∀ i, eLpNorm (Y i) 128 μ ≤ ENNReal.ofReal B) :
    eLpNorm (∑ i, Y i) 128 μ ≤ ENNReal.ofReal ((Fintype.card α:ℝ)*B) := by
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  exact finite_sum Finset.univ Y B (fun i _ => hm i) (fun i _ => hh i)

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem linear_colors (hf : Centered μ F B) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (a : ι → ℝ) (c : ι → α) (ha : (∑ i ∈ s, a i^2) ≤ D^2)
    (hi : ∀ r, iIndepFun (fun i : {i ∈ s | c i = r} => F i.1) μ) :
    eLpNorm (linear s a F) 128 μ ≤ ENNReal.ofReal ((Fintype.card α:ℝ)*(16*B*D)) := by
  let Y := fun r => linear {i ∈ s | c i = r} a F
  have he : linear s a F = ∑ r, Y r := by
    funext z
    rw [Finset.sum_apply]
    exact (Finset.sum_fiberwise s c (fun i => a i * F i z)).symm
  rw [he]
  refine norm_sum Y ?_ ?_
  · intro r
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul (hf.measured i)
  intro r
  exact one_sum hf hb hd a
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => sq_nonneg _)).trans ha) (hi r)

theorem array_colors (hf : Centered μ F B) (hg : Centered μ G C)
    (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (a : ι → κ → ℝ) (c : ι → α) (d : κ → β)
    (hu : ∀ i ∈ s, (u i).card ≤ K) (hv : ∀ j ∈ t, (v j).card ≤ K)
    (ha : (∑ i ∈ s, ∑ j ∈ t, a i j ^ 2) ≤ D ^ 2)
    (he : ∀ i ∈ s, ∀ j ∈ t, a i j ≠ 0 → Disjoint (u i) (v j))
    (hi : ∀ r q, ∀ s' ⊆ {i ∈ s | c i = r}, ∀ t' ⊆ {j ∈ t | d j = q},
      (∀ i ∈ s', ∀ j ∈ t', Disjoint (u i) (v j)) → iIndepFun (both s' t' F G) μ) :
    eLpNorm (array s t a F G) 128 μ ≤ ENNReal.ofReal
      ((Fintype.card α:ℝ)*((Fintype.card β:ℝ)*(254*B*C*(2^(K+K)*D)))) := by
  let X := fun r => array {i ∈ s | c i = r} t a F G
  let Y := fun r q => array {i ∈ s | c i = r} {j ∈ t | d j = q} a F G
  have he₁ : array s t a F G = ∑ r, X r := by
    funext z
    rw [Finset.sum_apply]
    exact (Finset.sum_fiberwise s c (fun i => ∑ j ∈ t, a i j * F i z * G j z)).symm
  have he₂ (r : α) : X r = ∑ q, Y r q := by
    funext z
    simp only [X,Y,array,Finset.sum_apply]
    rw [Finset.sum_comm (s:=Finset.univ)]
    refine Finset.sum_congr rfl ?_
    intro i _
    exact (Finset.sum_fiberwise t d (fun j => a i j * F i z * G j z)).symm
  rw [he₁]
  refine norm_sum X (fun _ => measurable_array _ _ a hf.measured hg.measured) ?_
  intro r
  rw [he₂]
  refine norm_sum (Y r) (fun _ => measurable_array _ _ a hf.measured hg.measured) ?_
  intro q
  have hr : {i ∈ s | c i = r} ⊆ s := Finset.filter_subset _ _
  have hq : {j ∈ t | d j = q} ⊆ t := Finset.filter_subset _ _
  refine separated_bound hf hg hb hc hd a (fun i h => hu i (hr h))
    (fun j h => hv j (hq h)) ?_ (fun i h j h' => he i (hr h) j (hq h')) (hi r q)
  refine le_trans ?_ ha
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hr
    (fun _ _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)) ?_
  exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg hq
    (fun _ _ _ => sq_nonneg _)

end Critical.Tangent.FreeSum
