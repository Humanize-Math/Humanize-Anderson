import Critical.AnnulusFreeMotionRows

/-! The two constants of the mean convolution.  Translation invariance
fixes one source cell.  The normalization cancels the exact count n^4
of ordered source positions. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory
set_option maxHeartbeats 440000

variable {E Ω α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype α] {n : ℕ} [NeZero n] {a : α → Cell n}

def scale (n : ℕ) := (1/(n:ℝ))^2

theorem scale_exact (n : ℕ) [NeZero n] : scale n ^ 2 * Fintype.card (Cell n) = 1 := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  unfold scale Cell
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  push_cast
  field_simp
  ring

def total (F : Cell n → Ω → ℝ) (z : Ω) := scale n * ∑ i, F i z

theorem average_cells (ha : Function.Injective a)
    (F : Cell n → Cell n → Ω → ℝ)
    (hi : ∀ i j, Integrable (F i j) μ) (H : Ω → ℝ)
    (he : ∀ z, H z = scale n ^ 2 * ∑ i, ∑ j, F i j z)
    (hs : ∀ i j, j-i ∉ Set.range a → (∫ z, F i j z ∂μ) = 0)
    (f : α → ℝ)
    (hc : ∀ t i, (∫ z, F i (i+a t) z ∂μ) = f t) :
    ∑ t, f t = ∫ z, H z ∂μ := by
  have hx (i : Cell n) : (∫ z, ∑ j, F i j z ∂μ) = ∑ t, f t := by
    rw [integral_finset_sum _ (fun j _ => hi i j)]
    rw [image_sum ha i _ (hs i)]
    exact Finset.sum_congr rfl fun t _ => hc t i
  simp_rw [he]
  rw [integral_const_mul,integral_finset_sum _ (fun i _ =>
    integrable_finset_sum _ (fun j _ => hi i j))]
  simp_rw [hx]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,scale_exact,one_mul]

structure Response (μ : Measure Ω) (n : ℕ) [NeZero n] (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  D : Cell n → Ω → E →L[ℝ] ℝ
  basis : Cell n → E
  primitive : Cell n → Ω → E
  Y : Cell n → Ω → ℝ
  constant_int : ∀ i j, Integrable (fun z => D j z (basis i)) μ
  primitive_int : ∀ i j, Integrable (fun z => D j z (primitive i z)) μ
  direct_law : ∀ i j, (μ.map fun z => D (i+j) z (basis i)) =
    μ.map (fun z => D j z (basis 0))
  pair_law : ∀ i j, (μ.map fun z => D (i+j) z (primitive i z)) =
    μ.map (fun z => D j z (primitive 0 z))

private theorem same_integral {f g : Ω → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (h : μ.map f = μ.map g) :
    (∫ z, f z ∂μ) = ∫ z, g z ∂μ := by
  have he := integral_map (f:=id) hf.aemeasurable measurable_id.aestronglyMeasurable
  have hu := integral_map (f:=id) hg.aemeasurable measurable_id.aestronglyMeasurable
  rw [h] at he
  exact he.symm.trans hu

namespace Response
variable (b : Response μ n E)

def mass (k : Cell n) := ∫ z, b.D k z (b.basis 0) ∂μ

def cross (k : Cell n) := ∫ z, b.D k z (b.primitive 0 z) ∂μ

def constantMode := scale n • ∑ i, b.basis i

def slope := ∫ z, scale n * ∑ j, b.D j z b.constantMode ∂μ

def variation := 2 * ∫ z, scale n ^ 2 * ∑ i, ∑ j, b.D j z (b.primitive i z) ∂μ

theorem mass_at (k i : Cell n) :
    (∫ z, b.D (i+k) z (b.basis i) ∂μ) = b.mass k := by
  exact same_integral (b.constant_int i _) (b.constant_int 0 k) (b.direct_law i k)

theorem cross_at (k i : Cell n) :
    (∫ z, b.D (i+k) z (b.primitive i z) ∂μ) = b.cross k := by
  exact same_integral (b.primitive_int i _) (b.primitive_int 0 k) (b.pair_law i k)

structure Reach (b : Response μ n E) (a : α → Cell n) : Prop where
  embedding : Function.Injective a
  direct : ∀ i j, j-i ∉ Set.range a → ∀ᵐ z ∂μ, b.D j z (b.basis i) = 0
  paired : ∀ i j, j-i ∉ Set.range a → ∀ᵐ z ∂μ, b.D j z (b.primitive i z) = 0

variable {b}

theorem Reach.mass (v : b.Reach a) :
    (∑ t, b.mass (a t)) = b.slope := by
  refine average_cells v.embedding (fun i j z => b.D j z (b.basis i)) b.constant_int
    (fun z => scale n * ∑ j, b.D j z b.constantMode) ?_ ?_ _ (fun t => b.mass_at (a t))
  · intro z
    simp only [constantMode,map_smul,map_sum,smul_eq_mul,← Finset.mul_sum,sq,mul_assoc]
    rw [Finset.sum_comm]
  · intro i j h
    exact (integral_congr_ae (v.direct i j h)).trans (integral_zero _ _)

theorem Reach.cross (v : b.Reach a) :
    (∑ t, b.cross (a t)) = b.variation/2 := by
  rw [variation,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine average_cells v.embedding (fun i j z => b.D j z (b.primitive i z)) b.primitive_int
    _ (fun z => rfl) ?_ _ (fun t => b.cross_at (a t))
  intro i j h
  exact (integral_congr_ae (v.paired i j h)).trans (integral_zero _ _)

theorem by_parts (X : Cell n → Ω → ℝ)
    (hi : ∀ i j, Integrable (fun z => X j z * b.Y i z) μ)
    (he : ∀ i j, (∫ z, b.D j z (b.primitive i z) ∂μ) = ∫ z, X j z * b.Y i z ∂μ) :
    b.variation = 2 * ∫ z, total X z * total b.Y z ∂μ := by
  unfold variation
  have hx (z) : total X z * total b.Y z = scale n ^ 2 * ∑ i, ∑ j, X j z * b.Y i z := by
    simp only [total,← Finset.sum_mul,← Finset.mul_sum]
    ring
  simp_rw [hx]
  rw [integral_const_mul,integral_const_mul,integral_finset_sum _ (fun i _ =>
    integrable_finset_sum _ (fun j _ => b.primitive_int i j)),integral_finset_sum _ (fun i _ =>
    integrable_finset_sum _ (fun j _ => hi i j))]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => b.primitive_int i j),
    integral_finset_sum _ (fun j _ => hi i j)]
  exact Finset.sum_congr rfl fun j _ => he i j

end Response
end Critical.Tangent.FreeSum
