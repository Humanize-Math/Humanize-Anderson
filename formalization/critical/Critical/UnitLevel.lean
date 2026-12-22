import Critical.TraceOverlap
import Critical.Bernoulli
import Critical.Nuclear
import Critical.TraceDifference

/-! Masked resolvents at unit damping. The spectrum and eigenvectors
can be chosen separately for every mask. Only measurability of the
tested matrix entries and of the scalar eigenvalues is used. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B : Ω → UnitTorusOperator)

def nuclearMean := ∫ ω, nuc (A ω - B ω) ∂μ

def siteMean {n : ℕ} (R : Cells.Mask n → Ω → UnitTorusOperator) (j : Fin n)
    (x : Cells.Mask n) :=
  nuclearMean μ (R (Function.update x j true)) (R (Function.update x j false))

def traceMean {n : ℕ} (Y : Cells.Mask n → Ω → ℝ) (x : Cells.Mask n) :=
  1 + ∫ ω, Y x ω ∂μ

structure UnitLevel (n : ℕ) where
  R : Cells.Mask n → Ω → UnitTorusOperator
  v : Cells.Mask n → Ω → LowProject.Basis
  e : Cells.Mask n → Ω → ℕ → ℝ
  modes : ∀ x j k, Measurable (fun ω => ⟪torusOperatorMode 1 k, v x ω j⟫_ℂ)
  eigen : ∀ x j, Measurable (fun ω => e x ω j)
  diag : ∀ x ω j, R x ω (v x ω j) = ((e x ω j:ℂ)-Complex.I)⁻¹ • v x ω j
  nuclear : ∀ x y ω, Nuclear (R x ω - R y ω)
  cost : ∀ x y, Integrable (fun ω => nuc (R x ω - R y ω)) μ

namespace UnitLevel
variable {μ} {n : ℕ} (p : UnitLevel μ n) (N : ℝ)

def Y (x : Cells.Mask n) (ω : Ω) := TraceOverlap.trace N (p.v x ω) (p.e x ω)

theorem nonnegative (x : Cells.Mask n) (ω : Ω) : 0 ≤ p.Y N x ω :=
  TraceOverlap.trace_nonneg _ _ _

theorem integrable [IsFiniteMeasure μ] (x : Cells.Mask n) : Integrable (p.Y N x) μ := by
  let f (j : ℕ) (ω : Ω) := LowProject.weight N (p.v x ω) j * (1+(p.e x ω j)^2)⁻¹
  have hn (j ω) : 0 ≤ f j ω := mul_nonneg (LowProject.weight_range N _ _).1 (by positivity)
  have he (ω : Ω) (J : Finset ℕ) : ∑ j ∈ J, f j ω ≤ LowProject.rank N := by
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) (LowProject.weight_sum N (p.v x ω) J)
    exact mul_le_of_le_one_right (LowProject.weight_range N _ _).1
      (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _)))
  have hs (ω : Ω) := summable_of_sum_le (fun j => hn j ω) (he ω)
  have hm : Measurable (p.Y N x) := by
    have hf (j : ℕ) : Measurable (f j) :=
      (LowProject.weight_measurable N j (p.modes x j)).mul
        (measurable_const.add ((p.eigen x j).pow_const (2:ℕ))).inv
    exact measurable_of_tendsto_metrizable' (f := fun J : Finset ℕ => fun ω => ∑ j ∈ J, f j ω)
      atTop (fun J => Finset.measurable_sum J (fun j _ => hf j))
      (tendsto_pi_nhds.mpr fun ω => (hs ω).hasSum)
  refine (integrable_const (LowProject.rank N)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_of_nonneg (p.nonnegative N x ω)]
  exact (hs ω).tsum_le_of_sum_le (he ω)

theorem congr {m : ℕ} (q : UnitLevel μ m) (x : Cells.Mask n) (y : Cells.Mask m)
    (ω : Ω) (hr : p.R x ω = q.R y ω) : p.Y N x ω = q.Y N y ω := by
  unfold Y
  rw [TraceDifference.spectral N (p.diag x ω), TraceDifference.spectral N (q.diag y ω),hr]

theorem change [IsFiniteMeasure μ] (j : Fin n) (x : Cells.Mask n) :
    |Cells.difference (traceMean μ (p.Y N)) j x| ≤ siteMean μ p.R j x := by
  let a := Function.update x j true
  let b := Function.update x j false
  have ha := p.integrable N a
  have hb := p.integrable N b
  change |(1 + ∫ ω, p.Y N a ω ∂μ) - (1 + ∫ ω, p.Y N b ω ∂μ)| ≤ _
  rw [add_sub_add_left_eq_sub, ← integral_sub ha hb]
  refine abs_integral_le_integral_abs.trans ?_
  exact integral_mono (ha.sub hb).abs (p.cost a b)
    (fun ω => TraceDifference.bound N (p.diag a ω) (p.diag b ω) (p.nuclear a b ω))

end UnitLevel
end Critical
