import Critical.CapFacesContinuity
import Critical.MassSurface

/-! Sweeping on separated faces, for a parameter of any dimension. -/
noncomputable section
namespace Critical.Cap.Faces
open Set Filter Topology
set_option maxHeartbeats 320000

variable (p : Faces) {X : Type*} [TopologicalSpace X] {D : Set X} {R : ℝ} {Y : X → ℝ}

def sweep (H : X → ℕ → ℝ → ℝ) (V : X → ℝ)
    (j : X → ℕ) (u : X → ℝ)
    (hV : ContinuousOn V D) (hp : ∀ x ∈ D, 0 < V x)
    (hc : ∀ i ≤ p.k, ContinuousOn (fun z : X × ℝ => H z.1 i z.2) (D ×ˢ p.arc i))
    (hs : ∀ x ∈ D, j x ≤ p.k ∧ u x ∈ p.arc (j x))
    (hx : ∀ x ∈ D, j x < p.k → 4*R*V x ≤ |H x (j x) (u x)|)
    (hy : ∀ x ∈ D, Y x = clip R (H x (j x) (u x)/V x))
    (hr : ∀ x ∈ D, ∀ i ≤ j x, ∀ t ∈ p.arc i, t ≤ u x →
      Nonempty (Radial R (V x) (H x i t) (H x (j x) (u x))
        (Real.exp (2*(u x-t))))) :
    Sweep R Y D where
  I := p.all
  compact := p.compact
  first := p.r 0
  last := p.last
  start := p.first
  finish := p.finish
  time := p.time
  stop z := u z + j z
  stops z hz := p.mem (hs z hz).1 (hs z hz).2
  q := V
  positive := hp
  variance := hV
  a := p.read H
  visible := (p.read_cont hc).mono (fun _ hz => ⟨hz.1,hz.2.1⟩)
  exit z hz ht := by
    obtain ⟨hi,hu⟩ := hs z hz
    rw [p.read_eq z _ hi hu]
    refine hx z hz (hi.lt_of_ne ?_)
    intro he
    rw [he] at hu ht
    exact (not_lt.mpr (add_le_add_right hu.1 _)) ht
  output z hz := by
    rw [p.read_eq z _ (hs z hz).1 (hs z hz).2]
    exact hy z hz
  radial z hz t ht ht' := by
    obtain ⟨hi,hu⟩ := hs z hz
    have hh := p.mono ht (p.mem hi hu) ht'
    rw [p.index_eq hi hu,p.time_eq hi hu] at hh
    rw [p.read_eq z _ hi hu,p.time_eq hi hu]
    exact hr z hz _ hh.1 _ (p.at_index ht).2 hh.2

end Critical.Cap.Faces

