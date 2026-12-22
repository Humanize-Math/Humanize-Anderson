import Critical.JointPointCut
import Critical.ContactVolumeSupply
import Critical.AlarmEndPhysical

/-! Controlled and stationary fields across the entire mesh, including
the final field after the last insertion. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

open Alarm.Mass.Force
namespace AdmissibleRecord

theorem control_stationary (he : AdmissibleRecord W φ q m L B J a) (hm : MovingProbes m)
    {j : ℕ} (hj : j ≤ a.r.k) {x : ℝ} (hx : x ∈ a.r.arc j) :
    Contact.HeatBudget.Controlled (courseField a j x) ∧
      Force.Stationary (supply P) (courseField a j x) x := by
  obtain ⟨M,p,r,d,ht,hp,hd,_,_,_,ha⟩ := he
  let ξ := p.i.y*Real.sqrt p.G.det/p.i.length - 1
  have hj' : j ≤ r.k := by rw [ha] at hj; exact hj
  have hx' : x ∈ r.arc j := by rw [ha] at hx; exact hx
  let u := r.onArc hj' hx'
  let y := m.tapeContact W φ q p r d ht hp hd u j
  let T := m.data W φ p.i r j
  have hh (z) : courseField a j x z = y.field (T z) := by
    rw [ha]
    have hh := m.read_field W φ q p r d ht hp hd u z ξ
    change y.field _ = courseField _ j (- -x) z at hh
    rw [neg_neg] at hh
    exact hh.symm
  constructor
  · have hb (z) : ‖y.b.V z‖ ≤ q.setup.potential / micro (L+1) B p.i := by
      let b := base p.i B p.c p.kinetic j
      let f := (m.replay r (Readout.reference p) j ⌊p.i.length⌋₊).flow r d.good.2.1.1 b
      have hc := base_clipped p.i B p.c p.kinetic j d.hl d.hb (point_mass p.size.length p.mass) z
      have hg := m.replay_geometry p.i r B p.c p.kinetic d.good.2.1.1 j
        (matrixCube_of_upper p.symm p.cube) ht rfl z
      exact Alarm.amplitude (f.run b z hp hc d.good hg) u.k u.stop
    have hc := Contact.field_controlled y (div_nonneg q.setup.bound
      (micro_pos d.hl d.hb p.i).le) hb
    obtain ⟨C,hC,hb'⟩ := hc.bound
    rw [show courseField a j x = y.field ∘ T from funext hh]
    exact ⟨fun f => (hc.meas f).comp (m.data_measurable W φ p.i r j),
      ⟨C,hC,fun z => hb' (T z)⟩,fun z => hc.symm (T z)⟩
  · refine Force.tape_stationary W φ p.i m r j y.field y.field_meas hh ?_ x
    intro z t f
    let hG := matrixCube_of_upper p.symm p.cube
    have hS : y.S = (Real.exp (-u.s))^2 := rfl
    refine Medium.shift (p := y.medium hG t rfl hS)
      (q := y.medium hG (move z t) rfl hS) (transport_matrix hG z) ?_ f
    exact (hm.replay r (Readout.reference p) d.good.2.1.1 j p.i B p.c p.kinetic z t
      (transport_matrix hG z) j).1

end AdmissibleRecord
end Critical.Shield.Method

