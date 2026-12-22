import Critical.AlarmSelect
import FixedMass.CoreStripMGFScaling
import FixedMass.CoreStripVarianceComparison

/-! The projected statistic is split into sums on independent interiors,
colored boundary strips and a uniformly small localization error.  The
interior variance carries coefficient one. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass MeasureTheory ProbabilityTheory Filter
open scoped Topology
set_option maxHeartbeats 650000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} {k : ℕ} {F : Z → ℝ}

structure Blocks (μ : Measure Z) (k : ℕ) (F : Z → ℝ) where
  n : ℕ
  l : Fin (k+1) → ℕ
  X : Fin n → Z → ℝ
  Y : ∀ c, Fin (l c) → Z → ℝ
  E : Z → ℝ
  sum : F = (fun z => ∑ i, X i z) + (fun z => ∑ c, ∑ i, Y c i z) + E
  mx : ∀ i, Measurable (X i)
  my : ∀ c j, Measurable (Y c j)
  me : Measurable E
  ix : iIndepFun X μ
  iy : ∀ c, iIndepFun (Y c) μ
  B : ℝ
  d : ℝ
  pos : 0 ≤ B ∧ 0 ≤ d
  bx : ∀ i z, |X i z| ≤ B
  by' : ∀ c j z, |Y c j z| ≤ B
  be : ∀ z, |E z| ≤ d
  cx : ∀ i, (∫ z, X i z ∂μ) = 0
  cy : ∀ c j, (∫ z, Y c j z ∂μ) = 0
  ce : (∫ z, E z ∂μ) = 0

namespace Blocks
variable (b : Blocks μ k F)

def core (z : Z) := ∑ i, b.X i z
def strip (z : Z) := ∑ c, ∑ i, b.Y c i z
def cost := ∑ c, ∑ i, ∫ z, b.Y c i z ^ 2 ∂μ

def bound (r u : ℝ) := |(1-2/r)⁻¹*u| * b.B +
  |((Fintype.card (Fin (k+1)) : ℝ) * (r*u))| * b.B + |r*u| * b.d

theorem finite [IsProbabilityMeasure μ] {r : ℝ} (hr : 2 < r) (u : ℝ) :
    Real.log (mgf F μ u) ≤ u^2/2*Real.exp (b.bound r u) *
      ((1-2/r)⁻¹ * ProbabilityTheory.variance b.core μ +
        ((Fintype.card (Fin (k+1)) : ℝ)*r) * b.cost + r*b.d^2) := by
  have he : mgf F μ u = mgf (fun z => b.core z + b.strip z + b.E z) μ u :=
    congrArg (fun f => mgf f μ u) b.sum
  rw [he]
  have hb := b.pos.1
  have hd := b.pos.2
  refine log_mgf_core_strip_decomposition_le b.X b.Y b.E b.mx b.my b.me b.ix b.iy
    (fun _ => b.B) (fun _ _ => b.B) b.d b.bx b.by' b.be b.cx b.cy b.ce u hr ?_ ?_ ?_
  · intro _
    unfold bound
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  · intro _ _
    unfold bound
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity)
  · unfold bound
    exact le_add_of_nonneg_left (by positivity)

private theorem total {I : Type} [Fintype I] (x : I → Z → ℝ) {a : I → ℝ}
    (hm : ∀ i, Measurable (x i)) (hx : ∀ i z, |x i z| ≤ a i) :
    Measurable (fun z => ∑ i, x i z) ∧ ∀ z, |∑ i, x i z| ≤ ∑ i, a i :=
  ⟨Finset.measurable_sum _ fun i _ => hm i,fun z =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hx i z)⟩

private theorem centered [IsProbabilityMeasure μ] {I : Type} [Fintype I]
    (x : I → Z → ℝ) {a : I → ℝ} (hm : ∀ i, Measurable (x i))
    (hx : ∀ i z, |x i z| ≤ a i) (hc : ∀ i, (∫ z, x i z ∂μ) = 0) :
    (∫ z, ∑ i, x i z ∂μ) = 0 := by
  have hi (i : I) : Integrable (x i) μ := (integrable_const (a i)).mono'
    (hm i).aestronglyMeasurable (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hx i z)
  rw [integral_finset_sum _ (fun i _ => hi i)]
  simp only [hc,Finset.sum_const_zero]

theorem compare [IsProbabilityMeasure μ] :
    |Real.sqrt (ProbabilityTheory.variance F μ)-Real.sqrt (ProbabilityTheory.variance b.core μ)| ≤
      Real.sqrt (ProbabilityTheory.variance b.strip μ)+b.d := by
  have hx := total b.X (a := fun _ => b.B) b.mx b.bx
  have hy (c) := total (b.Y c) (a := fun _ => b.B) (b.my c) (b.by' c)
  have hz := total (fun c z => ∑ i, b.Y c i z) (fun c => (hy c).1) (fun c => (hy c).2)
  have hx' := centered b.X (a := fun _ => b.B) b.mx b.bx b.cx
  have hy' (c) := centered (b.Y c) (a := fun _ => b.B) (b.my c) (b.by' c) (b.cy c)
  have hz' := centered (fun c z => ∑ i, b.Y c i z) (fun c => (hy c).1) (fun c => (hy c).2) hy'
  have H (X : Z → ℝ) {a : ℝ} (hm : Measurable X) (hb : ∀ z, |X z| ≤ a) : MemLp X 2 μ :=
    MemLp.of_bound hm.aestronglyMeasurable a (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z)
  have hv := abs_sqrt_variance_core_sub_le b.core b.strip b.E (H _ hx.1 hx.2)
    (H _ hz.1 hz.2) (H _ b.me b.be) hx' hz' b.ce b.pos.2 (.of_forall b.be)
  exact (congrArg (fun f => |Real.sqrt (ProbabilityTheory.variance f μ) -
    Real.sqrt (ProbabilityTheory.variance b.core μ)|) b.sum).trans_le hv

include b in
theorem integrable [IsProbabilityMeasure μ] (u : ℝ) : Integrable (fun z => Real.exp (u*F z)) μ := by
  have hx := total b.X (a := fun _ => b.B) b.mx b.bx
  have hy (c) := total (b.Y c) (a := fun _ => b.B) (b.my c) (b.by' c)
  have hz := total (fun c z => ∑ i, b.Y c i z) (fun c => (hy c).1) (fun c => (hy c).2)
  have hm : Measurable F := (congrArg Measurable b.sum).mpr ((hx.1.add hz.1).add b.me)
  let B := (∑ _ : Fin b.n, b.B) + (∑ c, ∑ _ : Fin (b.l c), b.B) + b.d
  have hh (z) : |F z| ≤ B := by
    have he : F z = b.core z + b.strip z + b.E z := congrFun b.sum z
    rw [he]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (hx.2 z) (hz.2 z))) (b.be z))
  refine (integrable_const (Real.exp (|u| * B))).mono' (hm.const_mul u).exp.aestronglyMeasurable
    (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr ((le_abs_self (u * F z)).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hh z) (abs_nonneg _)))

end Blocks
end Critical.Shield.Alarm

