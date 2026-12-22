import Critical.AnnulusFreeLinear

/-! A two-index estimate over separated families. The coefficients need
not factor through the two indices, and may have either sign. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory ProbabilityTheory
open scoped ENNReal
set_option maxHeartbeats 410000

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : ι ⊕ κ → Ω → ℝ} (s : Finset ι) (t : Finset κ) (a : ι → κ → ℝ)

def line (F : ι ⊕ κ → Ω → ℝ) (i : ι) (z : Ω) : ℝ :=
  ∑ j ∈ t, a i j * F (.inr j) z

def row (F : ι ⊕ κ → Ω → ℝ) (i : ι) (z : Ω) : ℝ := F (.inl i) z * line t a F i z

theorem line_meas (hm : ∀ i, Measurable (F i)) (i : ι) : Measurable (line t a F i) :=
  Finset.measurable_sum t (fun j _ => measurable_const.mul (hm (.inr j)))

theorem line_indep (hf : iIndepFun F μ) (hm : ∀ i, Measurable (F i)) (i : ι) :
    IndepFun (F (.inl i)) (line t a F i) μ := by
  let G : (t → ℝ) → ℝ := fun f => ∑ j : t, a i j * f j
  have hg : Measurable G := by unfold G;fun_prop
  have ht := apart hf hm (.inl i) (fun j : t => Sum.inr j.1) (by simp) hg
  have he : (fun z => G (fun j => F (.inr j.1) z)) = line t a F i := by
    funext z
    exact Finset.sum_coe_sort t (fun j => a i j * F (.inr j) z)
  rwa [he] at ht

theorem row_mem_cost (hf : iIndepFun F μ) (hm : ∀ i, Measurable (F i))
    (hp : ∀ i, MemLp (F i) 128 μ) (i : ι) :
    MemLp (row t a F i) 128 μ ∧ cost μ (row t a F i) =
      cost μ (F (.inl i)) * cost μ (line t a F i) := by
  have hy : MemLp (line t a F i) 128 μ :=
    mem_linear t (a i) (F:=fun j => F (.inr j)) (fun _ => hp _)
  exact independent_mul (hp _) hy (line_indep t a hf hm i)

theorem cross_indep (hf : iIndepFun F μ) (hm : ∀ i, Measurable (F i))
    (i : ι) (hi : i ∉ s) :
    IndepFun (F (.inl i)) (fun z => line t a F i z * part (row t a F) s z ^ 127) μ := by
  let r : s ⊕ t → ι ⊕ κ := Sum.elim (fun l => Sum.inl l.1) (fun j => Sum.inr j.1)
  have hr : ∀ k, r k ≠ .inl i := by
    rintro (⟨l,hl⟩|j)
    · simpa only [r,Sum.elim_inl,ne_eq,Sum.inl.injEq] using (show l ≠ i by
        intro h; exact hi (h ▸ hl))
    simp [r]
  let B : ι → (s ⊕ t → ℝ) → ℝ := fun k y => ∑ j : t, a k j * y (.inr j)
  let G : (s ⊕ t → ℝ) → ℝ := fun y => B i y * (∑ l : s, y (.inl l) * B l y)^127
  have hG : Measurable G := by unfold G B;fun_prop
  have hB (z : Ω) (k : ι) : B k (fun j => F (r j) z) = line t a F k z :=
    Finset.sum_coe_sort t (fun j => a k j * F (.inr j) z)
  have he : (fun z => G (fun j => F (r j) z)) =
      (fun z => line t a F i z * part (row t a F) s z ^ 127) := by
    funext z
    simp only [G,hB]
    exact congrArg (fun x : ℝ => line t a F i z * x ^ 127)
      (Finset.sum_coe_sort s (fun l => row t a F l z))
  have hd := apart hf hm (.inl i) r hr hG
  rwa [he] at hd

def two (F : ι ⊕ κ → Ω → ℝ) : Ω → ℝ := part (row t a F) s

theorem pair_weighted (hf : iIndepFun F μ) (hm : ∀ i, Measurable (F i))
    (hp : ∀ i, MemLp (F i) 128 μ) (hc : ∀ i, (∫ z, F i z ∂μ) = 0) :
    cost μ (two s t a F) ^ 2 ≤
      254^2 * ∑ i ∈ s, cost μ (F (.inl i))^2 * ∑ j ∈ t, a i j^2 * cost μ (F (.inr j))^2 := by
  classical
  have hrow := row_mem_cost t a hf hm hp
  have hcancel (u : Finset ι) (_ : u ⊆ s) (i : ι) (_ : i ∈ u) :
      (∫ z, row t a F i z * part (row t a F) (u.erase i) z ^ 127 ∂μ) = 0 := by
    let l := u.erase i
    have hu := cross_indep l t a hf hm i (by simp [l])
    have h₁ := (mem_part (F:=row t a F) (s:=l) (fun j _ => (hrow j).1)).1
    have h₂ := (line_meas t a hm i).aestronglyMeasurable (μ:=μ)
    have h₃ := h₂.mul (h₁.aemeasurable.pow_const (127:ℕ)).aestronglyMeasurable
    simp_rw [row,mul_assoc]
    exact (hu.integral_mul' (hp _).1 h₃).trans (by rw [hc,zero_mul])
  refine (centered_sum (row t a F) s (fun i _ => (hrow i).1) hcancel).trans ?_
  have hi : Function.Injective (Sum.inr : κ → ι ⊕ κ) := fun _ _ he => Sum.inr.inj he
  rw [sq (254:ℝ),mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro i _
  rw [(hrow i).2,mul_pow, mul_left_comm (254:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (linear_bound t (a i) (hf.precomp hi) (fun j => hm _) (fun j => hp _) (fun j => hc _))
    (sq_nonneg _)

end Critical.Tangent.FreeSum
