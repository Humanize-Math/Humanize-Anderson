import Critical.AnnulusFreeSum

/-! Independent rows and products. Only moments of order 128 are used. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory ProbabilityTheory
open scoped ENNReal
set_option maxHeartbeats 370000

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X Y : Ω → ℝ} {F : ι → Ω → ℝ}

theorem apart (hf : iIndepFun F μ) (hm : ∀ i, Measurable (F i))
    (i : ι) [Fintype κ] (r : κ → ι) (hr : ∀ k, r k ≠ i)
    {G : (κ → ℝ) → ℝ} (hg : Measurable G) :
    IndepFun (F i) (fun z => G (fun k => F (r k) z)) μ := by
  classical
  let s := Finset.univ.image r
  have hi : i ∉ s := by
    intro he
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp he
    exact hr k hk
  let a : κ → s := fun k => ⟨r k,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hc : Measurable (fun x : s → ℝ => G (fun k => x (a k))) :=
    hg.comp (measurable_pi_lambda _ fun k => measurable_pi_apply (a k))
  exact (hf.indepFun_finset {i} s (Finset.disjoint_singleton_left.mpr hi) hm).comp
    (measurable_pi_apply (⟨i,by simp⟩ : ({i} : Finset ι))) hc

theorem independent_mul (hx : MemLp X 128 μ) (hy : MemLp Y 128 μ) (h : IndepFun X Y μ) :
    MemLp (fun z => X z * Y z) 128 μ ∧ cost μ (fun z => X z * Y z) = cost μ X * cost μ Y := by
  have ha : Integrable (fun z => X z ^ 128) μ := by
    simpa only [Real.norm_eq_abs,(show Even (128:ℕ) by decide).pow_abs]
      using (show MemLp X ((128:ℕ):ℝ≥0∞) μ by norm_num;exact hx).integrable_norm_pow (by decide)
  have hb : Integrable (fun z => Y z ^ 128) μ := by
    simpa only [Real.norm_eq_abs,(show Even (128:ℕ) by decide).pow_abs]
      using (show MemLp Y ((128:ℕ):ℝ≥0∞) μ by norm_num;exact hy).integrable_norm_pow (by decide)
  have h₁ : IndepFun (fun z => X z ^ 128) (fun z => Y z ^ 128) μ :=
    h.comp (measurable_id.pow_const (128:ℕ)) (measurable_id.pow_const (128:ℕ))
  have hp : MemLp (fun z => X z * Y z) 128 μ := by
    apply (integrable_norm_rpow_iff (hx.1.mul hy.1) (by norm_num : (128:ℝ≥0∞) ≠ 0)
      (by norm_num)).mp
    have hi := h₁.integrable_mul ha hb
    simp only [show (128:ℝ≥0∞).toReal = ((128:ℕ):ℝ) by norm_num,Real.rpow_natCast,
      Pi.mul_apply,Real.norm_eq_abs,(show Even (128:ℕ) by decide).pow_abs,mul_pow]
    exact hi
  refine ⟨hp,(pow_left_inj₀ (cost_nn _ _) (mul_nonneg (cost_nn _ _) (cost_nn _ _))
    (by decide : (128:ℕ) ≠ 0)).mp ?_⟩
  rw [cost_power hp,mul_pow,cost_power hx,cost_power hy]
  simp_rw [mul_pow]
  exact h₁.integral_mul' ha.1 hb.1

def linear (s : Finset ι) (a : ι → ℝ) (F : ι → Ω → ℝ) (z : Ω) : ℝ :=
  ∑ i ∈ s, a i * F i z

theorem mem_linear (s : Finset ι) (a : ι → ℝ) (hf : ∀ i, MemLp (F i) 128 μ) :
    MemLp (linear s a F) 128 μ :=
  memLp_finset_sum s (f:=fun i z => a i * F i z) (fun i _ => (hf i).const_mul _)

theorem linear_bound (s : Finset ι) (a : ι → ℝ) (hf : iIndepFun F μ)
    (hm : ∀ i, Measurable (F i)) (hp : ∀ i, MemLp (F i) 128 μ)
    (hc : ∀ i, (∫ z, F i z ∂μ) = 0) :
    cost μ (linear s a F) ^ 2 ≤ 254 * ∑ i ∈ s, a i ^ 2 * cost μ (F i) ^ 2 := by
  classical
  let Y : ι → Ω → ℝ := fun i z => a i * F i z
  have hy : ∀ i, MemLp (Y i) 128 μ := fun i => (hp i).const_mul _
  have hx : iIndepFun Y μ := hf.comp (fun i x => a i * x) (by intro i;fun_prop)
  have hn : ∀ i, Measurable (Y i) := fun i => measurable_const.mul (hm i)
  have hw : ∀ i, (∫ z, Y i z ∂μ) = 0 := by
    intro i
    rw [show Y i = fun z => a i * F i z by rfl,integral_const_mul,hc, mul_zero]
  have hcancel (t : Finset ι) (_ : t ⊆ s) (i : ι) (_ : i ∈ t) :
      (∫ z, Y i z * part Y (t.erase i) z ^ 127 ∂μ) = 0 := by
    let u := t.erase i
    let G : (u → ℝ) → ℝ := fun y => (∑ j, y j)^127
    have hG : Measurable G := by unfold G;fun_prop
    have hv : IndepFun (Y i) (fun z => part Y u z ^ 127) μ := by
      have hh := apart hx hn i (fun j : u => j.1) (fun j => (Finset.mem_erase.mp j.2).1) hG
      have hsum : (fun z => G (fun j => Y j.1 z)) = (fun z => part Y u z ^ 127) := by
        funext z
        exact congrArg (fun x : ℝ => x ^ 127) (Finset.sum_coe_sort u (fun j => Y j z))
      rw [hsum] at hh
      exact hh
    have hq : AEStronglyMeasurable (fun z => part Y u z ^ 127) μ :=
      ((mem_part (F:=Y) (s:=u) (fun j _ => hy j)).1.aemeasurable.pow_const (127:ℕ)).aestronglyMeasurable
    rw [hv.integral_mul' (hy i).1 hq,hw,zero_mul]
  have hh := centered_sum Y s (fun i _ => hy i) hcancel
  simpa only [part,Y,linear,cost_smul,mul_pow,sq_abs] using hh

end Critical.Tangent.FreeSum
