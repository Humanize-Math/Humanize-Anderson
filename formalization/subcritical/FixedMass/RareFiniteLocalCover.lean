import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-! A uniform finite cover on every bounded window gives a finite
cover of the union, with a fixed factor in the radius. -/

open Metric Set

namespace FixedMass

theorem exists_global_finite_cover_of_uniform_local_covers
    {X : Type*} [MetricSpace X] (x₀ : X) {r : ℝ} (_hr : 0 ≤ r)
    {A : Set X} (N : ℕ)
    (hLocal : ∀ R : ℝ, 0 < R →
      ∃ c : Fin N → X, ∀ x ∈ A, dist x x₀ ≤ R → ∃ j, dist x (c j) ≤ r) :
    ∃ c : Fin N → X, ∀ x ∈ A, ∃ j, dist x (c j) ≤ 2*r := by
  induction N generalizing A with
  | zero =>
    refine ⟨fun j => Fin.elim0 j,?_⟩
    intro x hx
    obtain ⟨_,hCover⟩ := hLocal (dist x x₀+1) (by linarith only [dist_nonneg (x := x) (y := x₀)])
    obtain ⟨j,_⟩ := hCover x hx (le_add_of_nonneg_right zero_le_one)
    exact Fin.elim0 j
  | succ N ih =>
    by_cases hA : A.Nonempty
    · obtain ⟨a,ha⟩ := hA
      let S := A ∩ (closedBall a (2*r))ᶜ
      have hRest : ∀ R : ℝ, 0 < R →
          ∃ c : Fin N → X, ∀ x ∈ S, dist x x₀ ≤ R → ∃ j, dist x (c j) ≤ r := by
        intro R hR
        let R' := max R (dist a x₀)
        have hR' : 0 < R' := hR.trans_le (le_max_left _ _)
        obtain ⟨c,hC⟩ := hLocal R' hR'
        obtain ⟨j,hj⟩ := hC a ha (le_max_right _ _)
        refine ⟨fun k => c (j.succAbove k),?_⟩
        intro x hx hxR
        obtain ⟨i,hi⟩ := hC x hx.1 (hxR.trans (le_max_left _ _))
        have hij : i ≠ j := by
          intro he
          apply hx.2
          rw [mem_closedBall]
          have hTri := dist_triangle x (c j) a
          rw [he] at hi
          rw [dist_comm (c j) a] at hTri
          linarith only [hTri,hi,hj]
        obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hij
        exact ⟨k,by change dist x (c (j.succAbove k)) ≤ r; rw [hk]; exact hi⟩
      obtain ⟨c,hC⟩ := ih hRest
      refine ⟨Fin.cases a c,?_⟩
      intro x hx
      by_cases h : x ∈ closedBall a (2*r)
      · exact ⟨0,by simpa only [Fin.cases_zero] using mem_closedBall.mp h⟩
      · obtain ⟨i,hi⟩ := hC x ⟨hx,h⟩
        exact ⟨i.succ,by simpa only [Fin.cases_succ] using hi⟩
    · exact ⟨fun _ => x₀,fun x hx => (hA ⟨x,hx⟩).elim⟩

end FixedMass
