import Critical.TransitHeatTrust
import Critical.StripAllInward
import Critical.PivotBefore
import Critical.StripAlong

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatPassageInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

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


variable {y R : ℝ} {rates : Contact.Rates}

private theorem tracked (s : Gauge W φ m B A) (p : s.Shot y)
    (g : Gauge W φ m B (-w.1)) (hl : A ≤ -w.1) (hf : ⌊-w.1⌋₊ = ⌊A⌋₊)
    (hy : y ≤ -β*(-w.1)) :
    let a := g.sample w.2.1
    (s.grid.firstFace y) = a.r.firstFace y ∧ (s.grid.firstFace y) ≤ a.r.k := by
  intro a
  have heq : s.startTime = a.τ := (s.rolling_sync g w.2.1 hl hf).start
  have hy' : y ≤ a.r.logPoint a.r.k := by rw [final_radius]; exact hy
  obtain ⟨hk,_⟩ := s.grid.first_match a.r heq
    ((s.grid.logPoint_mono (Nat.zero_le _)).trans p.arc.1)
    (p.arc.2.trans (s.grid.log_terminal _)) hy'
  have h₀ : a.r.logPoint 0 ≤ y := by
    have hu := (s.grid.logPoint_mono (Nat.zero_le _)).trans p.arc.1
    rw [Mesh.logPoint,Nat.zero_min,s.grid.start] at hu
    change Real.log (Real.sqrt s.startTime) ≤ y at hu
    rw [heq] at hu
    rwa [Mesh.logPoint,Nat.zero_min,a.r.start]
  exact ⟨hk,hk.trans_le (a.r.first_spec h₀ hy').1⟩

/-- Only points strictly to the left of the observation are used. In
particular, the estimate applies at an insertion time without an
assumption on the value after the jump. -/
theorem rolling_cap (s : Gauge W φ m B A) (p : s.Shot y)
    (g : Gauge W φ m B (-w.1)) (hl : A ≤ -w.1) (hf : ⌊-w.1⌋₊ = ⌊A⌋₊)
    (hy : y ≤ -β*(-w.1)) (hs : s.BeforeShot w y R)
    {C : ℝ} (hc : 5*R < C) :
    let a := g.sample w.2.1
    withinCap a P (C*a.i.variance) (s.grid.firstFace y) := by
  intro a i hi t ht
  obtain ⟨he,hb'⟩ := tracked s p g hl hf hy
  have ht' : t < y := lt_of_not_ge fun h =>
    (not_le.mpr hi) (he.trans_le (a.r.first_le (h.trans ht.2)))
  have hb : Through (s.rolling (-w.1) w.2.1) P t R :=
    fun l h x hx hu => (s.ratio_le w l x _).mp (hs l h x hx (hu.trans_lt ht'))
  have h₀ : Through a P t R := (s.through g w.2.1 hl hf (ht'.trans_le hy)).mp hb
  have hh : i ≤ a.r.k :=
    hi.le.trans hb'
  exact (h₀ i hh t ht le_rfl).trans_lt (mul_lt_mul_of_pos_right hc a.i.variance_pos)

theorem Room.passage (h : s.Room w) (p : s.Shot y) (g : Gauge W φ m B (-w.1))
    (hp : w ∈ Plate β J A) (hf : ⌊-w.1⌋₊ = ⌊A⌋₊)
    (ht : 1 + Real.log (8*(2+1+B+1))/2 ≤ β*A/20)
    (hy : y ≤ -β*(-w.1)) (hs : s.BeforeShot w y R)
    (he : Inward (g.sample w.2.1) P R (rates.height φ β (2*J))) :
    h.Activation (s.grid.firstFace y) (Real.exp (-β*A)) ∧ ∀ k < (s.grid.firstFace y),
      ObservedRecord W φ q m 2 B (2*J) rates (g.sample w.2.1) k := by
  let a := g.sample w.2.1
  have hb : (s.grid.firstFace y) ≤ a.r.k := (tracked s p g hp.1 hf hy).2
  have hc := s.rolling_cap p g hp.1 hf hy hs
    (show 5*R < rates.height φ β (2*J) by linarith only [he.gap,he.large])
  have ht' := he.reliable.2 _ hb hc
  refine ⟨h.rolling_active p g hp hf ht hy le_rfl ht',?_⟩
  intro k hk
  exact ⟨g.valid hp.2.2,fun i hi => ht' i (hi.trans hk),
    fun i hi => hc i (hi.trans_le hk)⟩


end Gauge
end Critical.Shield.Method.Vary
