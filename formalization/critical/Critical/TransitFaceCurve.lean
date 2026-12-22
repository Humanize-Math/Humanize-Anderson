import Critical.TransitFaceKeep

/-! A common choice of the first face along a continuous curve at fixed
physical length gives a continuous stopped scalar on that curve. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFaceCurveInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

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



variable {D' ζ V E : ℝ}


namespace GateWindow
variable (h : GateWindow W φ m B J R N)
include h

theorem at_first (hL : N ≤ L) (hl : L ≤ 2*N)
    (g : Gauge W φ m.half B L) (hx : Trajectory.Body.Safe (β/2) J L x) :
    Face (g.sample x) (-β*N) ((g.sample x).r.firstFace (-β*N)) := by
  obtain ⟨i,hi⟩ := g.face hx (by linarith only [h.short]) hl (by linarith only [hL])
  rw [show -(β/2)*(2*N) = -β*N by ring] at hi
  exact (g.meter_read g hx hi le_rfl rfl).1

theorem signals (hr : 100 < R) (hL : N ≤ L) (hl : L ≤ 2*N)
    (g : Gauge W φ m.half B L) {f : ℝ → State} (hne : D.Nonempty)
    (hc : ContinuousOn f D) (hs : ∀ t ∈ D, Trajectory.Body.Safe (β/2) J L (f t)) :
    ∃ F : ℝ → ℝ, ContinuousOn F D ∧
      ∀ t ∈ D, CutSignal (g.sample (f t)) P R (-β*N) (F t) := by
  obtain ⟨S,hS⟩ := g.series hc hs
  obtain ⟨b,hb⟩ := hne
  let j := (g.sample (f b)).r.firstFace (-β*N)
  have he (t : ℝ) (ht : t ∈ D) :
      j = (g.sample (f t)).r.firstFace (-β*N) := by
    have hu := (h.at_first hL hl g (hs b hb)).inside
    have hv := (h.at_first hL hl g (hs t ht)).inside
    have hd : (g.sample (f b)).τ = (g.sample (f t)).τ := by
      change micro (2+1) B (record g.pos (f b)).i = micro (2+1) B (record g.pos (f t)).i
      rw [micro,micro,record_length,record_length]
    exact ((g.sample (f b)).r.first_match (g.sample (f t)).r hd
      (((g.sample (f b)).r.logPoint_mono (Nat.zero_le _)).trans hu.1)
      (hu.2.trans ((g.sample (f b)).r.log_terminal _))
      (hv.2.trans ((g.sample (f t)).r.log_terminal _))).1
  have hf (t) (ht : t ∈ D) : Face (S.course t) (-β*N) j := by
    rw [hS t ht,he _ ht]
    exact h.at_first hL hl g (hs _ ht)
  obtain ⟨F,hF,hcut⟩ := S.at_cut hr ⟨b,hb⟩ hf
    (fun t ht => by rw [hS t ht];exact g.valid (hs t ht))
    (fun t ht => by rw [hS t ht];exact h.inward hL (hs t ht) g)
  refine ⟨F,hF,?_⟩
  intro t ht
  have hu := hcut t ht
  unfold Series.height at hu
  rw [hS t ht,he _ ht] at hu
  exact hu

end GateWindow
end Critical.Shield.Method.Vary
