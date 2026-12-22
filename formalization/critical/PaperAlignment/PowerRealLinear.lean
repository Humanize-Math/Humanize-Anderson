import PaperAlignment.PowerRealSum
import Critical.AnnulusFreeMesh

noncomputable section
namespace Critical.Tangent.FreeSum.RealOrder
open MeasureTheory ProbabilityTheory Metric FixedMass
open scoped ENNReal FixedMass
local instance realMeshFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 670000
variable {q : ℝ}

variable {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X Y : Ω → ℝ} {F : ι → Ω → ℝ}

theorem independent_mul (hx : MemLp X (order q) μ) (hy : MemLp Y (order q) μ) (h : IndepFun X Y μ) :
    MemLp (fun z => X z * Y z) (order q) μ ∧ cost q μ (fun z => X z * Y z) = cost q μ X * cost q μ Y := by
  have ha : Integrable (fun z => |X z| ^ (power q)) μ := by
    simpa only [Real.norm_eq_abs, order_real]
      using (integrable_norm_rpow_iff hx.1 (order_ne q) (order_lt q)).mpr hx
  have hb : Integrable (fun z => |Y z| ^ (power q)) μ := by
    simpa only [Real.norm_eq_abs, order_real]
      using (integrable_norm_rpow_iff hy.1 (order_ne q) (order_lt q)).mpr hy
  have h₁ : IndepFun (fun z => |X z| ^ (power q)) (fun z => |Y z| ^ (power q)) μ :=
    h.comp ((show Measurable (fun x : ℝ => |x|) from continuous_abs.measurable).pow_const (power q)) ((show Measurable (fun x : ℝ => |x|) from continuous_abs.measurable).pow_const (power q))
  have hp : MemLp (fun z => X z * Y z) (order q) μ := by
    apply (integrable_norm_rpow_iff (hx.1.mul hy.1) (order_ne q) (order_lt q)).mp
    have hi := h₁.integrable_mul ha hb
    simp only [order_real,Pi.mul_apply,Real.norm_eq_abs,abs_mul,
      Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    exact hi
  refine ⟨hp,(Real.rpow_left_inj (cost_nn q _ _) (mul_nonneg (cost_nn q _ _) (cost_nn q _ _))
    (power_pos q).ne').mp ?_⟩
  rw [cost_power hp,Real.mul_rpow (cost_nn q _ _) (cost_nn q _ _),cost_power hx,cost_power hy]
  simp_rw [abs_mul,Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  exact h₁.integral_mul' ha.1 hb.1

theorem mem_linear (s : Finset ι) (a : ι → ℝ) (hf : ∀ i, MemLp (F i) (order q) μ) :
    MemLp (linear s a F) (order q) μ :=
  memLp_finset_sum s (f:=fun i z => a i * F i z) (fun i _ => (hf i).const_mul _)

theorem linear_bound (s : Finset ι) (a : ι → ℝ) (hf : iIndepFun F μ)
    (hm : ∀ i, Measurable (F i)) (hp : ∀ i, MemLp (F i) (order q) μ)
    (hc : ∀ i, (∫ z, F i z ∂μ) = 0) :
    cost q μ (linear s a F) ^ 2 ≤ (coeff q) * ∑ i ∈ s, a i ^ 2 * cost q μ (F i) ^ 2 := by
  classical
  let Y : ι → Ω → ℝ := fun i z => a i * F i z
  have hy : ∀ i, MemLp (Y i) (order q) μ := fun i => (hp i).const_mul _
  have hx : iIndepFun Y μ := hf.comp (fun i x => a i * x) (by intro i;fun_prop)
  have hn : ∀ i, Measurable (Y i) := fun i => measurable_const.mul (hm i)
  have hw : ∀ i, (∫ z, Y i z ∂μ) = 0 := by
    intro i
    rw [show Y i = fun z => a i * F i z by rfl,integral_const_mul,hc, mul_zero]
  have hcancel (t : Finset ι) (_ : t ⊆ s) (i : ι) (_ : i ∈ t) :
      (∫ z, Y i z * test q (part Y (t.erase i) z) ∂μ) = 0 := by
    let u := t.erase i
    let G : (u → ℝ) → ℝ := fun y => test q (∑ j, y j)
    have hG : Measurable G := by unfold G;exact (test_measurable q).comp (by fun_prop : Measurable (fun y : (u → ℝ) => ∑ j, y j))
    have hv : IndepFun (Y i) (fun z => test q (part Y u z)) μ := by
      have hh := apart hx hn i (fun j : u => j.1) (fun j => (Finset.mem_erase.mp j.2).1) hG
      have hsum : (fun z => G (fun j => Y j.1 z)) = (fun z => test q (part Y u z)) := by
        funext z
        exact congrArg (test q) (Finset.sum_coe_sort u (fun j => Y j z))
      rw [hsum] at hh
      exact hh
    have hq : AEStronglyMeasurable (fun z => test q (part Y u z)) μ :=
      ((test_measurable q).comp_aemeasurable (mem_part (F:=Y) (s:=u) (fun j _ => hy j)).1.aemeasurable).aestronglyMeasurable
    rw [hv.integral_mul' (hy i).1 hq,hw,zero_mul]
  have hh := centered_sum Y s (fun i _ => hy i) hcancel
  simpa only [part,Y,linear,cost_smul,mul_pow,sq_abs] using hh

structure Centered (q : ℝ) (μ : Measure Ω) (F : ι → Ω → ℝ) (B : ℝ) : Prop where
  measured : ∀ i, Measurable (F i)
  mean : ∀ i, (∫ z, F i z ∂μ) = 0
  mem : ∀ i, MemLp (F i) (order q) μ
  bound : ∀ i, cost q μ (F i) ≤ B

theorem Centered.pull (h : Centered q μ F B) (r : κ → ι) :
    Centered q μ (fun k => F (r k)) B :=
  ⟨fun _ => h.measured _,fun _ => h.mean _,fun _ => h.mem _,fun _ => h.bound _⟩

variable {Ω ι κ ζ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : ι → Ω → ℝ} {G : κ → Ω → ℝ} {B C D : ℝ} {K : ℕ}
  {s : Finset ι} {t : Finset κ} {u : ι → Finset ζ} {v : κ → Finset ζ}

theorem one_sum (hf : Centered q μ F B) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (a : ι → ℝ) (ha : (∑ i ∈ s, a i^2) ≤ D^2)
    (hi : iIndepFun (fun i : s => F i.1) μ) :
    eLpNorm (linear s a F) (order q) μ ≤ ENNReal.ofReal (coeff q*B*D) := by
  have hq := coeff_nn q
  refine (ENNReal.le_ofReal_iff_toReal_le (mem_linear s a hf.mem).2.ne (by positivity)).mpr ?_
  have he : linear s a F = linear Finset.univ (fun i : s => a i.1) (fun i : s => F i.1) :=
    funext fun z => (Finset.sum_coe_sort s (fun i => a i * F i z)).symm
  change cost q μ (linear s a F) ≤ _
  rw [he]
  refine (sq_le_sq₀ (cost_nn q _ _) (by positivity)).mp ?_
  refine (linear_bound _ _ hi (fun _ => hf.measured _) (fun _ => hf.mem _)
    (fun _ => hf.mean _)).trans ?_
  rw [mul_pow,mul_pow, mul_assoc ((coeff q)^2)]
  refine mul_le_mul (show coeff q ≤ coeff q^2 by nlinarith [coeff_ge q]) ?_
    (Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (sq_nonneg (coeff q))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (sq_nonneg _))
  rw [← Finset.sum_coe_sort s,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (cost_nn q _ _) (hf.bound i) _)
      (sq_nonneg _)).trans_eq (mul_comm _ _)

theorem norm_slices {α : Type*} [Fintype α] (Y : α → Ω → ℝ)
    (b : α → ℝ) (hb : ∀ i, 0 ≤ b i) (hB : 0 ≤ B) (hd : 0 ≤ D)
    (ha : (∑ i, b i) ≤ D^2)
    (hm : ∀ i, Measurable (Y i))
    (hh : ∀ i, eLpNorm (Y i) (order q) μ ≤ ENNReal.ofReal (B*Real.sqrt (b i))) :
    eLpNorm (∑ i, Y i) (order q) μ ≤ ENNReal.ofReal (Real.sqrt (Fintype.card α)*(B*D)) := by
  refine (eLpNorm_sum_le (fun i _ => (hm i).aestronglyMeasurable) (order_ge q)).trans ?_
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

theorem linear_sharp (hf : Centered q μ F B) (hb : 0 ≤ B) (hd : 0 ≤ D)
    (a : ι → ℝ) (c : ι → α) (ha : (∑ i ∈ s, a i^2) ≤ D^2)
    (hi : ∀ r, iIndepFun (fun i : {i ∈ s | c i = r} => F i.1) μ) :
    eLpNorm (linear s a F) (order q) μ ≤ ENNReal.ofReal (Real.sqrt (Fintype.card α:ℝ)*(coeff q*B*D)) := by
  let Y := fun r => linear {i ∈ s | c i = r} a F
  have he : linear s a F = ∑ r, Y r := by
    funext z
    rw [Finset.sum_apply]
    exact (Finset.sum_fiberwise s c (fun i => a i * F i z)).symm
  rw [he]
  refine norm_slices Y (fun r => ∑ i ∈ s with c i = r, a i^2)
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (coeff_nn q) hb)
    hd ((Finset.sum_fiberwise s c (fun i => a i^2)).trans_le ha) ?_ ?_
  · intro r
    exact Finset.measurable_sum _ fun i _ => measurable_const.mul (hf.measured i)
  intro r
  exact one_sum hf hb (Real.sqrt_nonneg _) a
    (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).ge (hi r)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (r : Regions UnitTorus μ) {n b : ℕ}
  {F G : Cell n → Ω → ℝ} {w B C D : ℝ}

theorem mesh_sum (hn : 0 < n) (hb : 2*w ≤ (b:ℝ)/n)
    (hf : Centered q μ F B) (hB : 0 ≤ B) (hd : 0 ≤ D)
    (a : Cell n → ℝ) (x : UnitTorus) (ha : (∑ i, a i^2) ≤ D^2)
    (hF : ∀ i, Measurable[r.info (closedBall (tile x i) w)] (F i)) :
    eLpNorm (linear Finset.univ a F) (order q) μ ≤ ENNReal.ofReal (colours b*(coeff q*B*D)) := by
  obtain ⟨c,hc⟩ := translated (b:=b) hn
  rw [← colours_eq]
  refine linear_sharp hf hB hd a c ha ?_
  intro e
  refine r.independent (U:=fun i => closedBall (tile x i.1) w) ?_ (fun _ => hF _)
  intro i j hij
  have he := ((Finset.mem_filter.mp i.property).2).trans
    ((Finset.mem_filter.mp j.property).2).symm
  exact ball_sep (hb.trans_lt (hc x _ _ (fun h => hij (Subtype.ext h)) he))


end Critical.Tangent.FreeSum.RealOrder



