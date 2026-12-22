import Critical.RadialAlong
import Critical.RadialPhases
import Critical.RadialInitialChanges

/-! Each recorded point may come with its own proof that the mesh
is legal. Its evolution agrees with the fixed grid of the family. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B L : ℝ} {q : Plan β} {m : Method q.setup}
  {f : ℝ → Course (Space Ω) m} {D : Set ℝ} {i : Cutoff}
  {r : Mesh q.setup N (micro (L+1) B i)} {p : ℝ → Record.Point N L}


namespace Along

def At (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (r : Mesh q.setup N (micro (L+1) B i)) (p : Record.Point N L)
    (a : Course (Space Ω) m) : Prop :=
  p.i.ε = i.ε ∧ ∃ (r' : Mesh q.setup N (micro (L+1) B p.i))
    (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i),
    r'.k = r.k ∧ r'.t = r.t ∧ Fits q.setup N ⌊p.i.length⌋₊ m.width.B ∧
    Principal p.kinetic ∧ β ≤ 10*q.δ ∧ a = course W φ q m p r' h p.c

variable {a : Course (Space Ω) m} {b : Record.Point N L} {j : ℕ}

theorem At.same (h : At W φ m r b a) :
    a.r.k = r.k ∧ a.r.logPoint = r.logPoint ∧ a.i = b.i := by
  obtain ⟨_,r',_,hk,ht,_,_,_,rfl⟩ := h
  exact ⟨hk,(same_mesh r r' hk ht).2.1,rfl⟩

theorem At.floor (h : At W φ m r b a) : 0 < (⌊i.length⌋₊ : ℝ) := by
  obtain ⟨he,_,h,_,_,_,_,_,_⟩ := h
  rw [Cutoff.length,← he]
  exact h.good.2.1.1

theorem At.phase (h : At W φ m r b a) (hn : 0 < (⌊i.length⌋₊ : ℝ)) (j : ℕ) :
    VaryMass.phase r hn (m.rule W r (Readout.reference b) ⌊i.length⌋₊)
      (Seed.sample φ (Seed.copy W 0) B b.i b.c b.kinetic) j = a.pre j := by
  obtain ⟨he,r',h,hk,ht,_,_,_,rfl⟩ := h
  have hn' : (⌊b.i.length⌋₊:ℝ) = ⌊i.length⌋₊ := by rw [Cutoff.length,Cutoff.length,he]
  exact phase_eq W m r r' hk ht hn h.good.2.1.1 hn' _ _ _

theorem At.gap (h : At W φ m r b a) (hj : j < r.k) (z : Space Ω) :
    Screen.Lower (Readout.reference b) (Screen.form ((a.pre j).A z))
      (r.t (j+1)) (10*q.setup.δ) := by
  obtain ⟨_,r',h,hk,ht,fit,hp,_,rfl⟩ := h
  have hj' : j < r'.k := by rwa [hk]
  rw [← ht]
  let d := Seed.sample φ (Seed.copy W 0) B b.i b.c b.kinetic
  exact m.gap W r' (matrixCube_of_upper b.symm b.cube) h.good.2.1.1 d fit h.good rfl hp
    (seed_commutes φ (Seed.copy W 0) B b.i b.c _) z
    (h.clipped (point_mass b.size.length b.mass) _ _) j hj'.le _
    (r'.step j hj').1 (r'.drift j hj').2

def snapshot (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (a : Course (Space Ω) m) (j : ℕ) :=
  restrictSample (restore_measurable W) (a.pre j)

theorem potentials (h : ∀ x ∈ D, At W φ m r (p x) (f x))
    (hc : ContinuousOn (fun x => (p x).c) D) (hg : ContinuousOn (fun x => (p x).g) D)
    (hG : ∀ u v, ContinuousOn (fun z => (p z).G u v) D)
    (hj : j ≤ r.k) (z : ℕ → Ω) :
    ContinuousOn (fun x => (snapshot W (f x) j).V z) D := by
  by_cases hd : D.Nonempty
  · obtain ⟨x₀,h₀⟩ := hd
    let hn := (h x₀ h₀).floor
    let d := VaryMatrix.start W φ B p
    have hu := VaryMatrix.initial_cont W φ B p (ε := i.ε) (fun x hx => (h x hx).1) hc hg z
    have ha (x) (hx : x ∈ D) (l : ℕ) :
        VaryMass.phase r hn (m.rule W r ((path p hG).symbol x) ⌊i.length⌋₊)
          (d x) l = (f x).pre l := (h x hx).phase hn l
    have hh := (path p hG).phases W m r hn d (restore W z) (fun _ _ => rfl) hu
      (fun x hx l hl => by rw [ha x hx]; exact (h x hx).gap hl _) hj
    exact hh.congr (fun x hx => by rw [ha x hx]; rfl)
  · rw [not_nonempty_iff_eq_empty.mp hd]
    intro x hx
    exact False.elim hx

end Along

end Critical.Shield.Method.Vary
