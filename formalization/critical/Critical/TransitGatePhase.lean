import Critical.TransitGatePair
import Critical.TransitGateSync
import Critical.RollingCommon
import Critical.TransitKeep

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitGatePhaseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 130000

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



private theorem contact_face {Z : Type} [MeasurableSpace Z] (μ : Measure Z)
    (d : Contact Z β) (ha : Screen.Near d.a β) (hb : β ≤ 1) :
    d.physicalMean μ = faceRead μ d.b d.S := by
  have he (z : Z) : d.fixedG z = faceGreen d.b d.S z := by
    have hu : IsDomainInverse (Local.op Screen.iso (d.b.A z) d.S) (d.fixedG z) := by
      have hh := (d.fixed_spec ha hb z).1
      unfold Local.op
      rw [d.corr_eq]
      exact hh
    have h : ∃ T, IsDomainInverse (Local.op Screen.iso (d.b.A z) d.S) T :=
      ⟨_,hu⟩
    rw [faceGreen,resolved,dif_pos h]
    exact hu.unique h.choose_spec
  unfold Contact.physicalMean faceRead Contact.base
  simp_rw [he]
  rw [inv_pow,div_eq_mul_inv,mul_comm]
  rfl

private theorem same_arc {τ τ' : ℝ} (u : Mesh q.setup M τ) (v : Mesh q.setup M τ')
    (he : u.k = v.k ∧ u.t = v.t) (hj : j ≤ u.k) (ht : t ∈ u.arc j) :
    j ≤ v.k ∧ t ∈ v.arc j := by
  have hh (i : ℕ) : u.logPoint i = v.logPoint i := by
    rw [Mesh.logPoint,Mesh.logPoint,he.1,he.2]
  refine ⟨hj.trans_eq he.1,?_⟩
  rwa [Mesh.arc,← hh,← hh]

theorem Gauge.read_face (v : Gauge W φ m B M) (hx : Trajectory.Body.Safe β J M x)
    (hf : Face (v.sample x) t j) (hn : Screen.Near (v.sample x).a β) :
    v.read x j t = faceRead (supply P) ((v.sample x).pre j) (Real.exp t^2) := by
  have hb : j ≤ (v.mesh x).k := hf.bound
  have ht : t ∈ (v.mesh x).arc j := hf.inside
  obtain ⟨hk,ht'⟩ := same_arc (q := q) (v.mesh x) v.grid (v.mesh_eq x) hb ht
  obtain ⟨d,hd⟩ := Reset.actual_solution v hx hk ht'
  rw [v.read_phase hf (principal v.pos x hx v.large),v.actual_mean hd,
    contact_face (supply P) d (by rwa [hd.symbol]) q.short,hd.phase,Contact.S,
    RealAxis.HeatSymbol.time,hd.time]

theorem Gauge.meter_face (v : Gauge W φ m B M) (hx : Trajectory.Body.Safe β J M x)
    (hf : Face (v.sample x) t j) (hn : Screen.Near (v.sample x).a β) :
    v.meter M x t = faceRead (supply P) ((v.sample x).pre ((v.sample x).r.firstFace t))
      (Real.exp t^2) := by
  obtain ⟨h,hh⟩ := v.meter_read v hx hf le_rfl rfl
  exact hh.trans (v.read_face hx h hn)

theorem final_square : Real.exp (a.r.logPoint a.r.k)^2 = a.finalTime := by
  rw [Mesh.logPoint,min_self,Real.exp_log (Real.sqrt_pos.mpr (a.r.pos _)),
    Real.sq_sqrt (a.r.pos _).le]
  rfl

theorem Gauge.mark_terminal (v : Gauge W φ m B M) (hx : Trajectory.Body.Safe β J M x)
    (hn : Screen.Near (v.sample x).a β) :
    v.mark x = m.terminalRead P (v.sample x) := by
  rw [mark,v.read_face hx (v.final_face x) hn,terminal_read_eq,← v.terminal x,final_square]

end Critical.Shield.Method.Vary

