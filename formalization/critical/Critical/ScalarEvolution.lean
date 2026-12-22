import Critical.ScalarEntry
import Critical.SeedWork

/-! Every prefix in the observation band comes from the same
deterministic mesh and the physical flow on all noise samples. -/
noncomputable section
namespace Critical.Readout
open PAM4D FixedMass MeasureTheory Readout Modes Seed
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 510000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {c L B : ℝ} {i : ℕ} (d : LocalPlan c) (q : Plan d.s.β)
  (p : Record.Point (scale i) L)
  (r : Mesh q.setup (scale i) (micro (L+1) B p.i))
  {hn : 0 < (⌊p.i.length⌋₊:ℝ)} {f : Paint (Ω × ℝ)} {x : ℝ}
  (z : EarlyTests (normalProduct P : Measure (Ω × ℝ)) q p.i x
    (Seed.sample φ W B p.i p.c p.kinetic) (Readout.reference p) r hn f)
  (h : Seed.Ready φ W q L B (scale i) p.i)
  (hp : Seed.Principal p.kinetic)
  (hx : |x| ≤ 2*d.s.β/1000)

def earlyLayers : p.Layers φ W q.setup.C d.s.β :=
  z.physical h.1 h.2 hp (point_mass p.size.length p.mass) hx _ (Seed.physical φ W p)

include z h hp hx in
theorem early_entry (hs : d.s.r i = Real.exp (-d.s.b*scale i))
    (hg : matrixCube p.G ((10*q.δ)/256)) :
    let a := earlyLayers d q p r z h hp hx
    ∃ b : EarlyEntry (d.linked q) p a, b.m < r.k ∧
      r.t b.m ≤ (d.s.r i)^2 ∧ (d.s.r i)^2 ≤ (1+10*q.δ/2)*r.t b.m := by
  intro a
  obtain ⟨m,hm,hu,hv⟩ := d.stop q i r h.1.hl h.1.hb h.1.low hs
  have he := hu.1
  rw [hs] at he
  have ht := z.prefix_sites h.1 h.2 hp (point_mass p.size.length p.mass) hx _
    (Seed.physical φ W p) (Real.exp_pos _) (d.price i).1 (d.price i).2 d.s.intermediate.le hm.le he
  refine ⟨⟨m,hm.le,le_rfl,hg,le_rfl,?_,ht⟩,hm,hu⟩
  intro ω
  let l := f.flow r hn
  let y := Seed.sample φ W B p.i p.c p.kinetic
  refine ⟨l.run y ω hp (h.1.clipped (point_mass p.size.length p.mass) p.kinetic ω)
    h.1.good (z.boxes ω),rfl,?_⟩
  change (layerTime (l.layer y) (micro (L+1) B p.i) m ≤ (d.s.r i)^2 ∧
    (d.s.r i)^2 ≤ (1+10*q.δ/2)*layerTime (l.layer y) (micro (L+1) B p.i) m) ∧
    (layerTime (l.layer y) (micro (L+1) B p.i) r.k ≤ (d.s.d i)^2 ∧
    (d.s.d i)^2 ≤ (1+10*q.δ/2)*layerTime (l.layer y) (micro (L+1) B p.i) r.k)
  rw [l.time y m,l.time y r.k]
  exact ⟨hu,hv⟩

end Critical.Readout
