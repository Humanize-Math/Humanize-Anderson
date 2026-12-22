import Critical.AnnulusFreeCovers

/-! Summing squared energies over colour classes gives the square root
of the number of colours in the moment bound. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory ProbabilityTheory
open scoped ENNReal
set_option maxHeartbeats 510000

variable {Ω ι κ ζ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : ι → Ω → ℝ} {G : κ → Ω → ℝ} {B C D : ℝ} {K : ℕ}
  {s : Finset ι} {t : Finset κ} {u : ι → Finset ζ} {v : κ → Finset ζ}

theorem norm_slices {α : Type*} [Fintype α] (Y : α → Ω → ℝ)
    (b : α → ℝ) (hb : ∀ i, 0 ≤ b i) (hB : 0 ≤ B) (hd : 0 ≤ D)
    (ha : (∑ i, b i) ≤ D^2)
    (hm : ∀ i, Measurable (Y i))
    (hh : ∀ i, eLpNorm (Y i) 128 μ ≤ ENNReal.ofReal (B*Real.sqrt (b i))) :
    eLpNorm (∑ i, Y i) 128 μ ≤ ENNReal.ofReal (Real.sqrt (Fintype.card α)*(B*D)) := by
  refine (eLpNorm_sum_le (fun i _ => (hm i).aestronglyMeasurable) (by norm_num)).trans ?_
  refine (Finset.sum_le_sum (fun i _ => hh i)).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg hB (Real.sqrt_nonneg (b i))),
    ← Finset.mul_sum,mul_left_comm]
  apply ENNReal.ofReal_le_ofReal
  refine mul_le_mul_of_nonneg_left ?_ hB
  refine (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (by positivity)).mp ?_
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg _))
  have hl := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : α => (1:ℝ))
    (fun i => Real.sqrt (b i))
  simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    Real.sq_sqrt (hb _)] using hl

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem linear_sharp (hf : Centered μ F B) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (a : ι → ℝ) (c : ι → α) (ha : (∑ i ∈ s, a i^2) ≤ D^2)
    (hi : ∀ r, iIndepFun (fun i : {i ∈ s | c i = r} => F i.1) μ) :
    eLpNorm (linear s a F) 128 μ ≤ ENNReal.ofReal (Real.sqrt (Fintype.card α:ℝ)*(16*B*D)) := by
  let Y := fun r => linear {i ∈ s | c i = r} a F
  have he : linear s a F = ∑ r, Y r := by
    funext z
    rw [Finset.sum_apply]
    exact (Finset.sum_fiberwise s c (fun i => a i * F i z)).symm
  rw [he]
  refine norm_slices Y (fun r => ∑ i ∈ s with c i = r, a i^2)
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (by norm_num) hb)
    hd ((Finset.sum_fiberwise s c (fun i => a i^2)).trans_le ha) ?_ ?_
  · intro r
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul (hf.measured i)
  intro r
  exact one_sum hf hb (Real.sqrt_nonneg _) a
    (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).ge (hi r)

theorem array_sharp (hf : Centered μ F B) (hg : Centered μ G C)
    (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (a : ι → κ → ℝ) (c : ι → α) (d : κ → β)
    (hu : ∀ i ∈ s, (u i).card ≤ K) (hv : ∀ j ∈ t, (v j).card ≤ K)
    (ha : (∑ i ∈ s, ∑ j ∈ t, a i j ^ 2) ≤ D ^ 2)
    (he : ∀ i ∈ s, ∀ j ∈ t, a i j ≠ 0 → Disjoint (u i) (v j))
    (hi : ∀ r q, ∀ s' ⊆ {i ∈ s | c i = r}, ∀ t' ⊆ {j ∈ t | d j = q},
      (∀ i ∈ s', ∀ j ∈ t', Disjoint (u i) (v j)) → iIndepFun (both s' t' F G) μ) :
    eLpNorm (array s t a F G) 128 μ ≤ ENNReal.ofReal
      (Real.sqrt (Fintype.card α:ℝ)*
        ((Real.sqrt (Fintype.card β:ℝ)*(254*B*C*2^(K+K)))*D)) := by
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
  let E := fun r => ∑ i ∈ s with c i = r, ∑ j ∈ t, a i j ^ 2
  have hn (r) : 0 ≤ E r :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine norm_slices X E hn (by positivity) hd
    ((Finset.sum_fiberwise s c _).trans_le ha)
    (fun _ => measurable_array _ _ a hf.measured hg.measured) ?_
  intro r
  rw [he₂,mul_assoc]
  let e := fun q => ∑ i ∈ s with c i = r, ∑ j ∈ t with d j = q, a i j ^ 2
  have hn' (q) : 0 ≤ e q :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine norm_slices (Y r) e hn' (by positivity) (Real.sqrt_nonneg _) ?_
    (fun _ => measurable_array _ _ a hf.measured hg.measured) ?_
  · rw [Real.sq_sqrt (hn r)]
    unfold e E
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ => (Finset.sum_fiberwise t d (fun j => a i j ^ 2)).le
  intro q
  have hr : {i ∈ s | c i = r} ⊆ s := Finset.filter_subset _ _
  have hq : {j ∈ t | d j = q} ⊆ t := Finset.filter_subset _ _
  rw [mul_assoc (254*B*C)]
  exact separated_bound hf hg hb hc (Real.sqrt_nonneg _) a (fun i h => hu i (hr h))
    (fun j h => hv j (hq h)) (Real.sq_sqrt (hn' q)).ge
    (fun i h j h' => he i (hr h) j (hq h')) (hi r q)

end Critical.Tangent.FreeSum
