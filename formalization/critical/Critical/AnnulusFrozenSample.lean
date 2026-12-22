import Critical.TransitCloudMesh
import Critical.TransitLockedFlow
import Critical.AnnulusFrozenSync
import Critical.TransitCloudReplay
import Critical.TransitEndVacancy

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenSampleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000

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

theorem frozen_coupled_mask {n : ℝ} (s : Gauge W φ m B A) (hn : 0 < n) (he : n = (⌊A⌋₊:ℝ))
    {w : Input} (g : s.Room w) (hg : -w.1 = A)
    (r : Mesh q.setup A (micro (2+1) B (record s.pos w.2.1).i))
    (ht : r.t = s.grid.t) (hk : r.k = s.grid.k) (z : ℕ → Ω) (l : ℕ) (hl : l < s.grid.k) :
    let p := record s.pos w.2.1
    m.masksAt W φ p.i r p.kinetic (Readout.reference p)
      hn p.c (restore W z) l = g.frozenMask l z := by
  exact (coupled_mask s hn he g hg r ht hk z l).trans (g.mask_sensor hl z)

theorem frozen_past_law {n : ℝ} (s : Gauge W φ m B A) (hn : 0 < n) (he : n = (⌊A⌋₊:ℝ))
    {w : Input} (g : s.Room w) (hg : -w.1 = A)
    (r : Mesh q.setup A (micro (2+1) B (record s.pos w.2.1).i))
    (ht : r.t = s.grid.t) (hk : r.k = s.grid.k) (k u f : ℕ) (D : ℝ)
    (hs : let p := record s.pos w.2.1
      (supply P).real {z | ¬ Cloud.CompactPast r (m.masksAt W φ p.i r
        p.kinetic (Readout.reference p) hn p.c z) k u f p.i.length} ≤ D) :
    (ν₀).real {z | ¬ Cloud.CompactPast s.grid (fun l => g.frozenMask l z) k u f A} ≤ D := by
  let p := record s.pos w.2.1
  let F z := m.masksAt W φ p.i r p.kinetic (Readout.reference p) hn p.c (restore W z)
  have heq : F = (fun z l => g.mask l z) :=
    funext fun z => funext fun l => coupled_mask s hn he g hg r ht hk z l
  have hh : (ν₀).real {z | ¬ Cloud.CompactPast r (F z) k u f p.i.length} ≤ D :=
    (m.compact_law W φ p.i r p.c p.kinetic (Readout.reference p) hn k u f p.i.length).le.trans hs
  have eq : p.i.length = A := record_length _ _
  rw [eq,heq] at hh
  have hm : (ν₀).real {z | ¬ Cloud.CompactPast s.grid (fun l => g.mask l z) k u f A} ≤ D := by
    simpa only [Cloud.CompactPast,ht,hk] using hh
  refine (measureReal_mono ?_).trans hm
  intro z hz hprev
  apply hz
  intro j hj hj' x
  obtain ⟨t,ht',hy⟩ := hprev j hj hj' x
  refine ⟨t,ht',fun l hl hc y hdy hnc => hy l hl hc y hdy ?_⟩
  change g.mask l z y ≠ 0
  rw [g.mask_sensor (hl.trans hj') z]
  exact hnc


end Gauge
end Critical.Shield.Method.Vary
