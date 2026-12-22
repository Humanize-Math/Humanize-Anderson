import Critical.AnnulusFreeArray

/-! The two-index estimate in its scale-uniform form. The independence
hypothesis only involves the two chosen subfamilies. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory ProbabilityTheory
open scoped ENNReal
set_option maxHeartbeats 440000

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : ι → Ω → ℝ} {G : κ → Ω → ℝ} {B C D : ℝ}

structure Centered (μ : Measure Ω) (F : ι → Ω → ℝ) (B : ℝ) : Prop where
  measured : ∀ i, Measurable (F i)
  mean : ∀ i, (∫ z, F i z ∂μ) = 0
  mem : ∀ i, MemLp (F i) 128 μ
  bound : ∀ i, cost μ (F i) ≤ B

theorem Centered.pull (h : Centered μ F B) (r : κ → ι) :
    Centered μ (fun k => F (r k)) B :=
  ⟨fun _ => h.measured _,fun _ => h.mean _,fun _ => h.mem _,fun _ => h.bound _⟩

def array (s : Finset ι) (t : Finset κ) (a : ι → κ → ℝ)
    (F : ι → Ω → ℝ) (G : κ → Ω → ℝ) (z : Ω) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ t, a i j * F i z * G j z

def both (s : Finset ι) (t : Finset κ) (F : ι → Ω → ℝ) (G : κ → Ω → ℝ) : s ⊕ t → Ω → ℝ :=
  Sum.elim (fun i => F i.1) (fun j => G j.1)

omit [MeasurableSpace Ω] in
theorem array_eq (s : Finset ι) (t : Finset κ) (a : ι → κ → ℝ) :
    array s t a F G = two Finset.univ Finset.univ
      (fun i : s => fun j : t => a i.1 j.1) (both s t F G) := by
  funext z
  rw [array,two,part,← Finset.sum_coe_sort s]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [row,line,Finset.mul_sum,← Finset.sum_coe_sort t]
  refine Finset.sum_congr rfl ?_
  intro j _
  simp only [both,Sum.elim_inl,Sum.elim_inr]
  ring

theorem array_bound (hf : Centered μ F B) (hg : Centered μ G C)
    (hb : 0 ≤ B) (hc : 0 ≤ C) (hd : 0 ≤ D)
    {s : Finset ι} {t : Finset κ} (a : ι → κ → ℝ)
    (hi : iIndepFun (both s t F G) μ)
    (ha : (∑ i ∈ s, ∑ j ∈ t, a i j ^ 2) ≤ D ^ 2) :
    eLpNorm (array s t a F G) 128 μ ≤ ENNReal.ofReal (254*B*C*D) := by
  let V := both s t F G
  let b := fun i : s => fun j : t => a i.1 j.1
  have hm : ∀ i, Measurable (V i) := by
    rintro (i|j)
    · exact hf.measured _
    exact hg.measured _
  have hp : ∀ i, MemLp (V i) 128 μ := by
    rintro (i|j)
    · exact hf.mem _
    exact hg.mem _
  have hz : ∀ i, (∫ z, V i z ∂μ) = 0 := by
    rintro (i|j)
    · exact hf.mean _
    exact hg.mean _
  have hm' : MemLp (two Finset.univ Finset.univ b V) 128 μ :=
    mem_part (F:=row Finset.univ b V) (fun i _ =>
      (row_mem_cost Finset.univ b hi hm hp i).1)
  have he : (∑ i, ∑ j, b i j ^ 2) ≤ D ^ 2 := by
    refine le_trans ?_ ha
    rw [← Finset.sum_coe_sort s]
    exact Finset.sum_le_sum (fun i _ => (Finset.sum_coe_sort t (fun j => a i j ^ 2)).le)
  rw [array_eq]
  refine (ENNReal.le_ofReal_iff_toReal_le hm'.2.ne (by positivity)).mpr ?_
  refine (sq_le_sq₀ (cost_nn _ _) (by positivity)).mp ?_
  refine (pair_weighted Finset.univ Finset.univ b hi hm hp hz).trans ?_
  have h₁ (i : s) : cost μ (V (.inl i)) ^ 2 ≤ B ^ 2 :=
    pow_le_pow_left₀ (cost_nn _ _) (hf.bound i) _
  have h₂ (j : t) : cost μ (V (.inr j)) ^ 2 ≤ C ^ 2 :=
    pow_le_pow_left₀ (cost_nn _ _) (hg.bound j) _
  simp only [mul_pow]
  rw [mul_assoc ((254:ℝ)^2) (B^2),mul_assoc ((254:ℝ)^2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [mul_assoc (B^2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (sq_nonneg _)) (sq_nonneg _))
  rw [Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i _
  refine mul_le_mul (h₁ i) ?_ (Finset.sum_nonneg fun _ _ => mul_nonneg
    (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => (mul_le_mul_of_nonneg_left (h₂ j)
    (sq_nonneg _)).trans_eq (mul_comm _ _)

end Critical.Tangent.FreeSum
