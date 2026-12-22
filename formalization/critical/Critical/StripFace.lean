import Critical.StripKept
import Critical.RadialTime

/-! Any weakly admissible point can be measured at the preceding
terminal radius. Thus the mass bound is strict on the entire zone. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

theorem Gauge.face (v : Gauge W φ m B M) (hz : Trajectory.Body.Safe β J M z)
    (hb : 2*β ≤ 1) (hm : M ≤ L) (hl : L ≤ 2*M) :
    ∃ i, Face (v.sample z) (-β*L) i := by
  obtain ⟨h₀,h₁⟩ := (v.valid hz).times hb
  rw [v.at_length z] at h₀ h₁
  have hn := neg_nonpos.mpr q.beta.le
  have ht := h₀.trans (mul_le_mul_of_nonpos_left hl hn)
  have he := (mul_le_mul_of_nonpos_left hm hn).trans_eq h₁.symm
  rcases locate_closed ht he with h|⟨i,hi,hu,hw⟩
  · exact ⟨_,le_rfl,by rw [(v.sample z).r.last_arc,mem_singleton_iff]; exact h⟩
  exact ⟨i,hi.le,hu,hw.le⟩

theorem Tube.measure (h : Tube W φ m B J R N) (hn : N ≤ M)
    (hz : Zone W φ m B (2*J) R (-β*L) M z)
    (hv : Through (v.sample z) P (-β*L) R)
    (hb : 2*β ≤ 1) (hm : M ≤ L) (hl : L ≤ 2*N) :
    ∃ i, CheckAt v z J R (-β*L) i := by
  obtain ⟨i,hi⟩ := v.face (hz.1.safe (mul_pos (by norm_num) h.mass)) hb hm
    (by linarith only [hn,hl])
  exact ⟨i,h.safe hn hz hv hi,hv,hi⟩

theorem Zone.every (hz : Zone W φ m B J R y M z) (v : Gauge W φ m B M)
    (hy : y < -β*M) : Through (v.sample z) P y R := by
  obtain ⟨u,hu⟩ := hz.2
  exact (u.through v z le_rfl rfl hy).mp ((u.through u z le_rfl rfl hy).mpr hu)

end Critical.Shield.Method.Vary
