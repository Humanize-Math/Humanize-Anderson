import FixedMass.Model
import Mathlib.Data.Set.Pairwise.Lattice
import Mathlib.Order.Zorn
import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# A finite measurable partition at the insertion radius

A maximal separated set is closed and discrete, hence finite on the
compact torus. Assign each point to the first open ball in an enumeration
that contains it. This gives a measurable choice even on overlaps.
-/
noncomputable section
namespace Critical.Seed
open FixedMass MeasureTheory
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

structure Cover (w : ℝ) where
  n : ℕ
  center : Fin n → UnitTorus
  label : UnitTorus → Fin n
  meas : Measurable label
  far : ∀ i j, i ≠ j → w ≤ dist (center i) (center j)
  near : ∀ z, dist z (center (label z)) ≤ w

private theorem net {w : ℝ} (hw : 0 < w) :
    ∃ s : Set UnitTorus, s.Finite ∧ (s.Pairwise fun x y => w ≤ dist x y) ∧
      ∀ z, ∃ y ∈ s, dist z y < w := by
  let S := {s : Set UnitTorus | s.Pairwise fun x y => w ≤ dist x y}
  have upper : ∀ c ⊆ S, IsChain (· ⊆ ·) c → ∃ t ∈ S, ∀ s ∈ c, s ⊆ t := by
    intro c hc h
    exact ⟨⋃₀ c, (Set.pairwise_sUnion h.directedOn).mpr (fun s hs => hc hs),
      fun s hs => Set.subset_sUnion_of_mem hs⟩
  obtain ⟨s, hs, hmax⟩ := zorn_subset S upper
  change s.Pairwise (fun x y => w ≤ dist x y) at hs
  have hf : s.Finite := by
    apply (Metric.isClosed_of_pairwise_le_dist hw hs).isCompact.finite
    apply singletons_open_iff_discrete.mp
    intro x
    refine Metric.isOpen_singleton_iff.mpr ⟨w, hw, ?_⟩
    intro y hy
    exact Subtype.ext (of_not_not fun h => not_lt_of_ge (hs y.property x.property h) hy)
  refine ⟨s, hf, hs, ?_⟩
  intro z
  by_contra! hz
  have hnew : insert z s ∈ S := hs.insert fun y hy _ =>
    ⟨hz y hy, (dist_comm y z).symm ▸ hz y hy⟩
  have hsub : insert z s ⊆ s := hmax hnew (Set.subset_insert z s)
  exact not_le.mpr hw (by simpa using hz z (hsub (Set.mem_insert z s)))

theorem cover {w : ℝ} (hw : 0 < w) : Nonempty (Cover w) := by
  classical
  obtain ⟨s, hf, hs, hn⟩ := net hw
  letI := hf.fintype
  let n := Fintype.card s
  let e : Fin n ≃ s := (Fintype.equivFin s).symm
  let c : Fin n → UnitTorus := fun j => e j
  have hnear (z : UnitTorus) : ∃ j, dist z (c j) < w := by
    obtain ⟨y, hy, hd⟩ := hn z
    exact ⟨e.symm ⟨y,hy⟩, by simpa [c] using hd⟩
  letI : Nonempty (Fin n) := ⟨(hnear 0).choose⟩
  obtain ⟨a, ha⟩ := exists_surjective_nat (Fin n)
  let P (z : UnitTorus) (m : ℕ) := dist z (c (a m)) < w
  have hp (z) : ∃ m, P z m := by
    obtain ⟨j,hj⟩ := hnear z
    obtain ⟨m,rfl⟩ := ha j
    exact ⟨m,hj⟩
  have hm : Measurable (fun z => Nat.find (hp z)) :=
    measurable_find hp (fun m => Metric.isOpen_ball.measurableSet)
  refine ⟨⟨n,c,fun z => a (Nat.find (hp z)), (measurable_of_countable a).comp hm,
    ?_, fun z => (Nat.find_spec (hp z) : dist z (c (a _)) < w).le⟩⟩
  intro i j hij
  exact hs (e i).property (e j).property (fun h => hij (e.injective (Subtype.ext h)))

end Critical.Seed
