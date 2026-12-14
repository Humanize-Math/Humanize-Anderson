import FixedMass.RareEuclideanHeat
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.Compact

/-! Countable weighted approximations on each fixed compact support.
The admissible class is inherited by every test in the selected family. -/

open Function Metric PAM4D Set
open scoped Topology

noncomputable section
namespace FixedMass

theorem exists_rareWeightedTest_dense_on_ball
    (R : ℝ) (E : Set C(Coordinates 4, ℝ)) (hE : E.Nonempty)
    (hSupport : ∀ f ∈ E, ∀ x ∉ closedBall (0 : Coordinates 4) R, f x = 0) :
    ∃ seq : ℕ → C(Coordinates 4, ℝ), (∀ n, seq n ∈ E) ∧
      ∀ f ∈ E, ∀ ε > (0 : ℝ), ∃ n : ℕ,
        ∀ x, (1+‖x‖)^12*‖seq n x-f x‖ < ε := by
  classical
  let K := closedBall (0 : Coordinates 4) R
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let F (f : C(Coordinates 4, ℝ)) : C(K, ℝ) :=
    ⟨fun x ↦ (1+‖(x : Coordinates 4)‖)^12*f x,
      (((continuous_const.add (continuous_norm.comp continuous_subtype_val)).pow _).mul
        (f.continuous.comp continuous_subtype_val))⟩
  let V := Set.range (fun f : E ↦ F f.1)
  letI : Nonempty V := by
    obtain ⟨f,hf⟩ := hE
    exact ⟨⟨F f,⟨⟨f,hf⟩,rfl⟩⟩⟩
  obtain ⟨s,hs⟩ := TopologicalSpace.exists_dense_seq V
  choose t ht using fun n ↦ (s n).property
  refine ⟨fun n ↦ (t n).1,fun n ↦ (t n).2,?_⟩
  intro f hf ε hε
  let p : V := ⟨F f,⟨⟨f,hf⟩,rfl⟩⟩
  obtain ⟨n,hn⟩ := (Metric.denseRange_iff.mp hs) p ε hε
  refine ⟨n,fun x ↦ ?_⟩
  by_cases hx : x ∈ K
  · have h' := (ContinuousMap.dist_apply_le_dist (f := F (t n).1) (g := F f) ⟨x,hx⟩).trans_lt
      (show dist (F (t n).1) (F f) < ε from by
        have htn := ht n
        change F (t n).1 = (s n).1 at htn
        rw [htn]
        exact (dist_comm _ _).trans_lt hn)
    change dist ((1+‖x‖)^12*(t n).1 x) ((1+‖x‖)^12*f x) < ε at h'
    rwa [dist_eq_norm,← mul_sub,norm_mul,Real.norm_of_nonneg (by positivity)] at h'
  · rw [hSupport _ (t n).2 x hx,hSupport f hf x hx,sub_self,norm_zero,mul_zero]
    exact hε

end FixedMass
