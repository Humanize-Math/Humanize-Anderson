import Critical.CollarTape
import Critical.LocalFees

/-! No spectral weight is charged when the selected site is silent.
The rank certificate in this case can use the zero subspace. -/
noncomputable section
namespace Critical.Shield.Method
open Seed Collar PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped ContinuousMap FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 600000

variable {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (i : Cutoff) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)

private theorem blank : Nonempty (RankCost 0 0 0 0) := by
  refine ⟨{ A := 0, B := 0, V := 0, K := 0, S := ⊥
            range := by simp
            error := by simpa only [sub_zero] using nuclear_zero
            rank := by simp
            cost := by simp
            op := by simp
            remainder := by simp }⟩

theorem no_cost {J : ℝ → ℝ} {a h : ℝ} (hJ : ∀ u ∈ Set.Ioc (0:ℝ) h, J (a+u) = 0) :
    Nonempty (Anchor J a h 0) := by
  refine ⟨⟨0,fun _ => 0,0,integrableOn_zero,?_,by simp⟩⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  rw [hJ u hu]
  exact blank

theorem same_event (t : Fin (r.tiles j).n) {v y : Tape j}
    (h : m.Preserves i r B c d a hn j v y) :
    y ∈ m.event i r B c d a hn j t ↔ v ∈ m.event i r B c d a hn j t := by
  let p := m.panel i r B c d a hn j j
  change (∃ z, p.label z = t ∧ p.m y z ≠ 0) ↔ ∃ z, p.label z = t ∧ p.m v z ≠ 0
  rw [show p.m y = p.m v from h j le_rfl]

theorem silent (t : Fin (r.tiles j).n) (X : ℝ → Experiment j (r.tiles j).n)
    (b h : ℝ) (E : Set UnitTorus) (A δ : ℝ)
    (hv : (X b).2.1 ∉ m.event i r B c d a hn j t)
    (hp : ∀ u ∈ Set.Ioc (0:ℝ) h, m.Preserves i r B c d a hn j (X b).2.1 (X (b+u)).2.1) :
    Nonempty (Anchor (fun v => m.jumpCost i r B c d a hn j t (X v)) b h
      (m.spectralCost i r B c d a hn j t E A δ (X b))) := by
  rw [spectralCost,Set.indicator_of_not_mem hv]
  exact no_cost fun u hu => m.jumpCost_inactive i r B c d a hn j t _
    (mt (m.same_event i r B c d a hn j t (hp u hu)).mp hv)

end Critical.Shield.Method
