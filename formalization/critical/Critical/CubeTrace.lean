import Critical.CubeApprox
import Critical.SiteAverage

/-! No spectral gap on the real axis is used to pay for the trace
norm remainder. The imaginary shift by i bounds each inverse by one. -/
noncomputable section
namespace Critical.Cube
open PAM4D FixedMass MeasureTheory ShortTest Modes Seed Readout Filter
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

structure Trace (T : UnitTorusOperator) (r D : ℝ) where
  S : Submodule ℂ UnitTorusL2
  [finite : FiniteDimensional ℂ S]
  rank : (Module.finrank ℂ S:ℝ) ≤ r
  K : UnitTorusOperator
  range : ∀ u, K u ∈ S
  error : NuclearTail (T-K) D 0

variable {T A : UnitTorusOperator} {r B D : ℝ}

theorem trace (h : Approx T r D) (hc : ColumnBound basis A B) {a : ℝ} (ha : 0 < a) :
    Nonempty (Trace (A.adjoint * T) r ((a^2*B + a⁻¹^2*D)/2)) := by
  obtain ⟨V,hV,hr,K,hK,he⟩ := h.transfer hc ha
  exact ⟨{ S := V, rank := hr, K := K, range := hK, error := he }⟩

namespace Trace
variable (h : Trace T r D)
include h

theorem smul {a : ℝ} (ha : 0 ≤ a) : Nonempty (Trace (a • T) r (a*D)) := by
  letI := h.finite
  refine ⟨{ S := h.S, rank := h.rank, K := a • h.K, range := ?_, error := ?_ }⟩
  · intro u
    rw [ContinuousLinearMap.smul_apply,← Complex.coe_smul]
    exact h.S.smul_mem _ (h.range u)
  · rw [← smul_sub]
    exact h.error.smul_nonneg ha

theorem neg : Nonempty (Trace (-T) r D) := by
  letI := h.finite
  refine ⟨{ S := h.S, rank := h.rank, K := -h.K, range := fun u => h.S.neg_mem (h.range u), error := ?_ }⟩
  rw [show -T - -h.K = -(T-h.K) by abel]
  exact h.error.neg

theorem price {A B : UnitTorusOperator} (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1)
    {c ε : ℝ} (hc : ‖A*T*B‖ ≤ c) (he : (r+1)*D ≤ ε) :
    Nonempty (RankCost (nuc (A*T*B)) r c ε) := by
  letI := h.finite
  have hr := (Nat.cast_nonneg _).trans h.rank
  have hp := h.error.nuclear.nonneg
  refine ⟨{ A := A, B := B, V := T, K := h.K, S := h.S, range := h.range, error := h.error.nuclear, rank := h.rank, cost := rfl, op := hc, remainder := ?_ }⟩
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) he
  exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) hp) hB).trans
    ((mul_le_of_le_one_left hp hA).trans h.error.nuc_le)

end Trace
variable {Z : Type} [MeasurableSpace Z]

theorem damped (d e : Sample Z) (hg : d.ref.D = e.ref.D) (ω : Z)
    (h : Trace (e.V ω - d.V ω) r D)
    {c ε : ℝ} (hc : ‖d.damped ω-e.damped ω‖ ≤ c) (he : (r+1)*D ≤ ε) :
    Nonempty (RankCost (nuc (d.damped ω-e.damped ω)) r c ε) := by
  rw [d.damped_sub e hg ω] at hc ⊢
  exact h.price (d.damped_norm ω) (e.damped_norm ω) hc he

end Critical.Cube
