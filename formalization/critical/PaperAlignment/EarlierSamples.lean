import PaperAlignment.EarlierTransfer

/-! A single exceptional set for the whole grid, on the actual product law.
The bound on the number of cells is fixed before the window exponent. -/

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierSamplesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 290000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Alarm.OffBall Alarm.OffBall.Source
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem sample_history (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hu : β ≤ 1/100000000) {H : ℝ} (hH : 0 ≤ H) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup), Family m → 103 < m.H →
      q.δ ≤ β → ∀ R J : ℝ, ∃ n : ℕ, ∀ p : ℕ, ∀ᶠ A in atTop,
      ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w),
      -w.1 = A → Trajectory.Body.Safe β J A w.2.1 →
      withinCap (s.sample w.2.1) P (R*(s.sample w.2.1).i.variance) (s.sample w.2.1).r.k →
      ∃ D : Set (ℕ → Ω), MeasurableSet D ∧ (ν₀).real D ≤ 2*Real.exp (-H*A) ∧
        ∀ z ∉ D, Cloud.RecentCells s.grid (fun r => h.mask r z) s.grid.k n p := by
  filter_upwards [paper_clusters W φ 2 (by norm_num) hu hH] with B hc
  intro q m hm hh hδ R J
  obtain ⟨_,K,_,_,_,_,ha⟩ := hc q m hm hh hδ R J
  refine ⟨⌈K⌉₊,?_⟩
  intro p
  filter_upwards [ha ((p+4:ℕ):ℝ),eventually_ge_atTop (1:ℝ)] with A ht hn s w h hw hx hcap
  let a := record s.pos w.2.1
  let r := s.mesh w.2.1
  have he : 0 < (⌊a.i.length⌋₊:ℝ) := (s.start w.2.1).good.2.1.1
  have hG := matrixCube_of_upper a.symm a.cube
  obtain ⟨E,_,hp,hs⟩ := ht (c := a.c) (x := a.i.y*Real.sqrt a.G.det/a.i.length - 1)
    hG he r (s.valid hx) hcap
  obtain ⟨D,hD,hp',hs'⟩ := transfer_history (m := m) (W := W) (φ := φ) (d := a.kinetic)
    (a := Readout.reference a) (c := a.c) (p := p) (K := K) hn he r E (fun u hu => (hs u hu).2.1)
  refine ⟨D,hD,hp'.trans hp,?_⟩
  intro z hz
  obtain ⟨hk,ht'⟩ := s.mesh_eq w.2.1
  have hlen : a.i.length = A := record_length _ _
  refine move_history r s.grid ht' hk ?_ (hs' z hz)
  exact s.coupled_mask he (by rw [hlen]) h hw r ht' hk z

#print axioms sample_history

end Gauge
end Critical.Shield.Method.Vary