import FixedMass.RareWeightedSmoothDensity
import FixedMass.RareWeightedL2Extension

/-! One countable collection suffices for all compact supports in the
diagonal selection. The limiting error extends in both arguments. -/

open Filter Function MeasureTheory Metric PAM4D Set
open scoped ContDiff ENNReal NNReal Topology

noncomputable section
namespace FixedMass

structure RareWeightedProbeFamily where
  test : ℕ → ℕ → C(Coordinates 4, ℝ)
  smooth : ∀ R i, ContDiff ℝ ∞ (test R i : Coordinates 4 → ℝ)
  support : ∀ R i, tsupport (test R i : Coordinates 4 → ℝ) ⊆ closedBall 0 ((R:ℝ)+1)
  approx : ∀ (R : ℕ) (f : C(Coordinates 4, ℝ)), HasCompactSupport (f : Coordinates 4 → ℝ) →
    tsupport (f : Coordinates 4 → ℝ) ⊆ closedBall 0 (R:ℝ) →
    ∀ ε > (0 : ℝ), ∃ n, ∀ x, (1+‖x‖)^12*‖test R n x-f x‖ < ε

theorem exists_rareWeightedProbeFamily : Nonempty RareWeightedProbeFamily := by
  choose seq hSeq hApprox using fun R : ℕ ↦
    exists_rareWeightedSmooth_dense_on_enlargement (R:ℝ) (Nat.cast_nonneg _)
  exact ⟨⟨seq,fun R i ↦ (hSeq R i).1,fun R i ↦ (hSeq R i).2,hApprox⟩⟩

namespace RareWeightedProbeFamily

theorem compact (d : RareWeightedProbeFamily) (R i : ℕ) :
    HasCompactSupport (d.test R i : Coordinates 4 → ℝ) :=
  (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure (d.support R i)

theorem lipschitz (d : RareWeightedProbeFamily) (R i : ℕ) :
    ∃ B : ℝ≥0, LipschitzWith B (d.test R i : Coordinates 4 → ℝ) :=
  exists_lipschitzWith_of_rareSmooth_compact (d.smooth R i) (d.compact R i)

def asLp (d : RareWeightedProbeFamily) (R i : ℕ) : EuclideanRealL2 :=
  ((d.test R i).continuous.memLp_of_hasCompactSupport (d.compact R i)).toLp (d.test R i)

theorem coe_asLp (d : RareWeightedProbeFamily) (R i : ℕ) :
    ⇑(d.asLp R i) =ᵐ[volume] d.test R i :=
  MemLp.coeFn_toLp _

private theorem outside (d : RareWeightedProbeFamily) (R i : ℕ) {x : Coordinates 4}
    (hx : x ∉ closedBall (0 : Coordinates 4) ((R:ℝ)+1)) : d.test R i x = 0 := by
  exact not_ne_iff.mp (fun hn ↦ hx (d.support R i (subset_tsupport _ hn)))

set_option maxHeartbeats 1300000 in
theorem limit_bound (d : RareWeightedProbeFamily)
    (F : EuclideanRealL2 → EuclideanRealL2 → ℝ)
    (hLeft : ∀ y, Continuous (fun x ↦ F x y)) (hRight : ∀ x, Continuous (F x))
    (C : ℝ)
    (hCountable : ∀ R S i j A B,
      (∀ z, (1+‖z‖)^12*‖d.test R i z‖ ≤ A) →
      (∀ z, (1+‖z‖)^12*‖d.test S j z‖ ≤ B) →
      ‖F (d.asLp R i) (d.asLp S j)‖ ≤ C*A*B)
    (f k : C(Coordinates 4, ℝ))
    (hf : HasCompactSupport (f : Coordinates 4 → ℝ)) (hk : HasCompactSupport (k : Coordinates 4 → ℝ))
    (u v : EuclideanRealL2) (hu : ⇑u =ᵐ[volume] f) (hv : ⇑v =ᵐ[volume] k)
    (A B : ℝ) (hA : ∀ z, (1+‖z‖)^12*‖f z‖ ≤ A) (hB : ∀ z, (1+‖z‖)^12*‖k z‖ ≤ B) :
    ‖F u v‖ ≤ C*A*B := by
  have hBall (g : C(Coordinates 4, ℝ)) (hg : HasCompactSupport (g : Coordinates 4 → ℝ)) :
      ∃ R : ℕ, tsupport (g : Coordinates 4 → ℝ) ⊆ closedBall 0 (R:ℝ) := by
    obtain ⟨R,hR⟩ := hg.isBounded.subset_closedBall (0 : Coordinates 4)
    exact ⟨⌈max 0 R⌉₊,hR.trans (closedBall_subset_closedBall ((le_max_right _ _).trans (Nat.le_ceil _)))⟩
  obtain ⟨R,hR⟩ := hBall f hf
  obtain ⟨S,hS⟩ := hBall k hk
  have hZero (g : C(Coordinates 4, ℝ)) (N : ℕ) (hg : tsupport (g : Coordinates 4 → ℝ) ⊆ closedBall 0 (N:ℝ))
      (z : Coordinates 4) (hz : z ∉ closedBall (0:Coordinates 4) ((N:ℝ)+1)) : g z = 0 := by
    exact not_ne_iff.mp (fun hn ↦
      hz (closedBall_subset_closedBall (le_add_of_nonneg_right zero_le_one) (hg (subset_tsupport _ hn))))
  have hEach (i : ℕ) (D : ℝ) (hD : ∀ z, (1+‖z‖)^12*‖d.test R i z‖ ≤ D) :
      ‖F (d.asLp R i) v‖ ≤ C*D*B :=
    rare_weighted_limit_bound_on_ball ((S:ℝ)+1) (d.test S) k
      (fun j z ↦ d.outside S j) (hZero k S hS) (d.approx S k hk hS) (d.asLp S) v (d.coe_asLp S) hv
      (F (d.asLp R i)) (hRight _) hB (fun j G hG ↦ hCountable R S i j D G hD hG)
  have hFinal := rare_weighted_limit_bound_on_ball ((R:ℝ)+1) (d.test R) f
    (fun i z ↦ d.outside R i) (hZero f R hR) (d.approx R f hf hR) (d.asLp R) u (d.coe_asLp R) hu
    (fun x ↦ F x v) (hLeft v) (C := C*B) hA
    (fun i D hD ↦ (hEach i D hD).trans_eq (by ring))
  exact hFinal.trans_eq (by ring)

end RareWeightedProbeFamily
end FixedMass
