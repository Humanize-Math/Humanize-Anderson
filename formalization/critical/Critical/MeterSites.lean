import Critical.MeterAverage

/-! Regularity of every mean measurement at every active site.
The estimate is on an ambient neighborhood even when the site is
the first or last visit of a grid. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (NearLip Rules Sensors stateBox)

theorem Gauge.meter_index (s : Gauge W φ m B A) (hl : A ≤ L) (hu : L ≤ 2*A) :
    s.grid.firstFace (-β*L) ≤ s.grid.k ∧ -β*L ∈ s.grid.arc (s.grid.firstFace (-β*L)) := by
  obtain ⟨r⟩ := s.old_exists 0 (by linarith only [s.step,q.small]) hl hu
  have he : s.grid.logPoint 0 = r.logPoint 0 := by
    rw [Mesh.logPoint,Mesh.logPoint,min_eq_left (Nat.zero_le _),min_eq_left (Nat.zero_le _),
      r.start,s.grid.start]
  have hs : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
  have hr : r.logPoint r.k = -β*L := s.old_terminal 0 r
  exact s.grid.first_spec (he.le.trans ((r.logPoint_mono (Nat.zero_le _)).trans_eq hr))
    ((mul_le_mul_of_nonpos_left hl (neg_nonpos.mpr q.beta.le)).trans_eq hs.symm)

theorem meter_regular (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R : ℝ) :
    ∀ᶠ N in atTop, ∀ {n : ℕ} {L A : ℝ}, ∀ g : Gauge W φ m B A, ⌊A⌋₊ = n → N ≤ A →
      ∀ w : Input, A ≤ -w.1 → Site W φ m B J R N L n w → NearLip (g.view (-β*L)) w := by
  filter_upwards [Gauge.rooms W φ m B J R] with N hn
  intro n L A g he ha w hw hs
  obtain ⟨hj,hy⟩ := g.meter_index (hw.trans hs.top) (by linarith only [ha,hs.short])
  obtain ⟨C,hC,hc⟩ := g.view_change hj hy
  exact ⟨C,hC,{u | g.Room u},hn g he ha w hw hs,fun _ h _ g => hc h g⟩

theorem ObservesMean.of_structure {r : Rules}
    (hc : ∀ᶠ N in atTop, ∀ n, stateBox n ⊆ r.domain N n)
    (hi : ∀ᶠ N in atTop, ∀ n, ∃ b : Sensors State,
      r.tests N n = Views W φ m B J R N (cost r N) n b) :
    ∀ᶠ N in atTop, ObservesMean W φ m B J R N r := by
  filter_upwards [hc,hi,meter_regular W φ m B J R] with N h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

end Critical.Shield.Method.Vary
