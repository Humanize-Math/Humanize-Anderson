import Critical.AlarmIncrementMark
import FixedMass.PhysicalCoupledPoissonDecay

/-! Finite sums over intervals and jumps. The bound is uniform in
both the number of pieces and their individual colorings. A separate
exception is allowed for microscopic clipping. -/
noncomputable section
namespace Critical.Shield.Alarm.Increment
open FixedMass MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {X : Z → ℝ} {K L r J : ℝ} {p : ℕ}

variable {η H e : ℝ} {bad : Set Z}

def UnitCost (μ : Measure Z) (X : Z → ℝ) (L r K : ℝ) (p : ℕ) : Prop :=
  Nonempty (Ordinary μ X L r K p) ∨ Nonempty (Marked μ X L r K p)

def budget (K : ℝ) := ordinary K 4 + marked K 4

theorem budget_nn (hk : 0 < K) : 0 ≤ budget K :=
  add_nonneg (ordinary_nn hk (by norm_num)) (marked_nn hk (by norm_num))

theorem UnitCost.bound (a : UnitCost μ X L r K p) (hk : 0 < K)
    (hl : 1 ≤ L) (hr : 0 < r) (hc : K*count r ≤ Real.exp L) :
    μ.real {z | fee (budget K) L r p < |X z|} ≤ 4*Real.exp (-(4*L)) := by
  rcases a with ⟨⟨a⟩⟩|⟨⟨a⟩⟩
  · exact (measureReal_mono fun _ hz => lt_of_le_of_lt (fee_mono hl hr p
      (le_add_of_nonneg_right (marked_nn hk (by norm_num : (0:ℝ) < 4)))) hz).trans
      (a.tail hk (by norm_num) hl hr hc)
  · exact (measureReal_mono fun _ hz => lt_of_le_of_lt (fee_mono hl hr p
      (le_add_of_nonneg_left (ordinary_nn hk (by norm_num : (0:ℝ) < 4)))) hz).trans
      (a.tail hk (by norm_num) hl hr hc)

structure Row (μ : Measure Z) (X : Z → ℝ) (L η K H e : ℝ) (p : ℕ) (bad : Set Z) where
  I : Type
  [cells : Fintype I]
  length : (Fintype.card I:ℝ) ≤ K*(1+Real.log L)
  r : I → ℝ
  pos : ∀ i, 0 < r i
  width : ∀ i, r i ≤ 1
  logarithmic : ∀ i, count (r i) ≤ K*(1+Real.log L)^4
  series : ∑ i, count (r i)*r i^2 ≤ K*count η*η^2
  Y : I → Z → ℝ
  part : ∀ i, UnitCost μ (Y i) L (r i) K p
  expansion : ∀ᵐ z ∂μ, z ∉ bad → |X z| ≤ H*|∑ i, Y i z| + e

def cost (K : ℝ) := budget K * (2*K)

def drift (K L : ℝ) (p : ℕ) := budget K*K^2*small L (p+5)

theorem cost_nn (hk : 0 < K) : 0 ≤ cost K :=
  mul_nonneg (budget_nn hk) (by positivity)

omit [IsProbabilityMeasure μ] in
theorem Row.price (a : Row μ X L η K H e p bad) (hk : 0 < K) (hl : 1 ≤ L) :
    letI := a.cells
    ∑ i, fee (budget K) L (a.r i) p ≤ cost K*η^2*count η + drift K L p := by
  letI := a.cells
  have hh := Real.log_nonneg hl
  have hs := small_nonneg hl p
  have hc := budget_nn hk
  have h₁ : ∑ i, count (a.r i) ≤ K^2*(1+Real.log L)^5 := by
    refine (Finset.sum_le_sum (fun i _ => a.logarithmic i)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right a.length (by positivity)).trans_eq (by ring)
  have h₂ : (∑ i, a.r i^3) ≤ K*count η*η^2 := by
    refine le_trans (Finset.sum_le_sum ?_) a.series
    intro i _
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right ((a.width i).trans (one_count _)) (sq_nonneg _)
  simp_rw [fee, mul_add (count _),← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right h₁ hs) a.series) h₂) hc).trans_eq
    (by unfold cost drift small; rw [pow_add]; ring)

theorem Row.tail (a : Row μ X L η K H e p bad) (hk : 0 < K) (hH : 0 ≤ H) (hl : 1 ≤ L)
    (hc : K*(K*(1+Real.log L)^4) ≤ Real.exp L) :
    μ.real {z | H*(cost K*η^2*count η + drift K L p)+e < |X z|} ≤
       μ.real bad + K*(1+Real.log L)*(4*Real.exp (-(4*L))) := by
  letI := a.cells
  let F (i : a.I) := fee (budget K) L (a.r i) p
  let S := {z | (∑ i, F i) < |∑ i, a.Y i z|}
  have ht : μ.real S ≤ K*(1+Real.log L)*(4*Real.exp (-(4*L))) := by
    refine (measureReal_finset_sum_abs_gt_le Finset.univ a.Y F _ (fun i _ =>
      (a.part i).bound hk hl (a.pos i)
        ((mul_le_mul_of_nonneg_left (a.logarithmic i) hk.le).trans hc))).trans ?_
    rw [Finset.card_univ]
    exact mul_le_mul_of_nonneg_right a.length (by positivity)
  refine le_trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_))
    ((measureReal_union_le bad S).trans (add_le_add le_rfl ht))
  filter_upwards [a.expansion] with z hz hz'
  by_cases hb : z ∈ bad
  · exact Or.inl hb
  refine Or.inr ?_
  change (∑ i, F i) < |∑ i, a.Y i z|
  refine lt_of_not_ge ?_
  intro h
  exact not_lt_of_ge ((hz hb).trans (add_le_add
    (mul_le_mul_of_nonneg_left (h.trans (a.price hk hl)) hH) le_rfl)) hz'

end Critical.Shield.Alarm.Increment

