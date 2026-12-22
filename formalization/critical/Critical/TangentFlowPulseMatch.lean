import Critical.TransitHeatTrust
import Critical.RollingThrough
import Critical.RadialReading

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentPulseMatchInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 160000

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



namespace Room
variable {M y : ℝ}
private theorem mesh_alignment {τ τ' t : ℝ} (r : Mesh q.setup N τ) (p : Mesh q.setup M τ')
    (he : τ = τ') (hr : j < r.k) (ht : t ∈ r.arc j)
    (hv : t < p.logPoint p.k) :
    j < p.k ∧ t ∈ p.arc j ∧ ∀ l ≤ j, r.t l = p.t l := by
  subst τ'
  have hp : j < p.k := lt_of_not_ge fun h =>
    (not_le.mpr hv) (((p.log_before r le_rfl (h.trans_lt hr)).trans (r.logPoint_mono h)).trans ht.1)
  refine ⟨hp,⟨(p.log_before r hp.le hr).trans ht.1,?_⟩,fun l hl =>
    le_antisymm (r.clock_before p (hl.trans hr.le) (hl.trans_lt hp))
      (p.clock_before r (hl.trans hp.le) (hl.trans_lt hr))⟩
  rcases eq_or_lt_of_le (show j+1 ≤ p.k from hp) with h|h
  · rw [h]
    exact hv.le
  exact ht.2.trans (r.log_before p hr h)

private theorem pulse_transfer {a b : Course (Space Ω) m}
    (hs : Sync b a) (hj : j < b.r.k) (hy : y ∈ b.r.arc j) (ht : y < a.r.logPoint a.r.k) :
    j < a.r.k ∧ y ∈ a.r.arc j ∧ courseField b j y = courseField a j y := by
  obtain ⟨hk,hy',he⟩ := mesh_alignment (q:=q) b.r a.r hs.start hj hy ht
  refine ⟨hk,hy',?_⟩
  unfold courseField
  rw [hs.symbol,hs.phase j he]

theorem pulse_arc (h : s.Room w) (g : Gauge W φ m B (-w.1))
    (hl : A ≤ -w.1) (hf : ⌊-w.1⌋₊ = ⌊A⌋₊)
    (hj : j < s.grid.k) (hy : y ∈ s.grid.arc j) (ht : y < -β*(-w.1)) :
    let a := g.sample w.2.1
    j < a.r.k ∧ y ∈ a.r.arc j ∧
      courseField (s.fixedCourse h.pos w.2.1) j y = courseField a j y := by
  have hs : Sync (s.fixedCourse h.pos w.2.1) (g.sample w.2.1) := by
    rw [s.fixed_rolling hl]
    exact s.rolling_sync g w.2.1 hl hf
  have hj' : j < (s.fixedCourse h.pos w.2.1).r.k := hj
  have hy' : y ∈ (s.fixedCourse h.pos w.2.1).r.arc j := hy
  have ht' : y < (g.sample w.2.1).r.logPoint (g.sample w.2.1).r.k :=
    ht.trans_eq (final_radius (g.sample w.2.1)).symm
  have hp := pulse_transfer (j:=j) (y:=y) (a:=g.sample w.2.1)
    (b:=s.fixedCourse h.pos w.2.1) hs hj' hy' ht'
  exact hp

end Room
end Gauge
end Critical.Shield.Method.Vary

