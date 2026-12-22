import Critical.NodeEntry
import Critical.AlarmReal
import Critical.CollarEmpty

/-! The reference Hamiltonian commutes with complex conjugation.
At inactive sites the two shifted observations agree pointwise. -/
noncomputable section
namespace Critical.Shield.Method
open Seed Collar PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped ContinuousMap FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 600000

variable {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (i : Cutoff) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)


open Collar.Node

theorem reflects (hd : ∀ u, d.D (unitTorusDomainConjugation u) =
    unitTorusL2Conjugation (d.D u))
    (x : Cells.Mask (r.tiles j).n) (ω : Tape j) :
    Reflects (((m.staged i r B c d a hn j j).sample x).A ω) := by
  let f := (m.staged i r B c d a hn j j).sample x
  intro u
  have h : f.ref = d := (m.replay r a j n).principal r hn (base i B c d j) j
  change f.A ω (unitTorusDomainConjugation u) = unitTorusL2Conjugation (f.A ω u)
  rw [Sample.apply,Sample.apply,h]
  change d.D (unitTorusDomainConjugation u) + f.V ω (unitTorusL2Conjugation u) =
    unitTorusL2Conjugation (d.D u + f.V ω u)
  rw [map_add,hd]
  exact congrArg (_ + ·) (m.staged_real i r B c d a hn j j x ω u).symm

theorem empty_charge {A t h : ℝ} (hA : 0 ≤ A) {J : ℝ → ℝ}
    (hj : ∀ u ∈ Set.Ioc (0:ℝ) h, J (t+u) = 0) :
    Nonempty (ExtraLift.Collar J t h 0 A) := by
  refine ⟨⟨fun _ => 0,fun _ => 0,0,0,0,le_rfl,by simp,by simp,by simp,by simp,?_,by simpa using hA⟩⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  simp [hj u hu]

variable {c₀ : ℝ} (e : Schedule c₀) (m₀ u v : ℕ) (t : Fin (r.tiles j).n)

def difference (z : Experiment j (r.tiles j).n) :=
  signed (m.staged i r B c d a hn j j) z.1 t z.2.1 e m₀ u v

theorem difference_zero (z : Experiment j (r.tiles j).n)
    (hz : z.2.1 ∉ m.event i r B c d a hn j t) :
    m.difference i r B c d a hn j e m₀ u v t z = 0 := by
  have he := (m.panel i r B c d a hn j j).sample_eq (m.staged i r B c d a hn j j)
    rfl t z.1 (ω := z.2.1) hz
  rw [difference,signed,observation,observation,nodes,nodes,he,sub_self]

end Critical.Shield.Method
