import Critical.TransitArcShorter

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shortArcDoubleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




variable {η : ℝ} {V : ℝ}

/-- The seed and the testing rule are unchanged when stopping earlier. -/
def earlierPlan (q : Plan β) (h : 0 < η) (u : η ≤ 1) : Plan η where
  beta := h
  short := u
  δ := q.δ
  pos := q.pos
  small := q.small
  g := q.g
  ratio := q.ratio
  step := q.step
  M := q.M
  amp := q.amp
  K := q.K
  p := q.p
  R := q.R
  kernel := q.kernel
  spread := q.spread

def earlierMethod (m : Method q.setup) (h : 0 < η) (u : η ≤ 1) :
    Method (earlierPlan q h u).setup where
  D := m.D
  moment := m.moment
  width := m.width
  d := m.d
  probes := m.probes
  C := m.C
  size := m.size
  H := m.H
  pos := m.pos

def doubleMethod (m : Method q.setup) (hu : 2*β ≤ 1) :=
  earlierMethod m (show 0 < 2*β from mul_pos (by norm_num) q.beta) hu

private theorem earlier_witness (h : 0 < η) (u : η ≤ 1) (he : η = β)
    (v : Gauge W φ m B M) (hh : Margin (v.sample z) P y V) :
    ∃ g : Gauge W φ (earlierMethod m h u) B M, Margin (g.sample z) P y V := by
  subst η
  exact ⟨v,hh⟩

theorem GateState.earlier (h : GateState W φ m B J V L M z) (hu : 2*β ≤ 1)
    (hl : L ≤ 2*M) (v : Gauge W φ m B M) (g : Gauge W φ m.half B M)
    (f : Gauge W φ (doubleMethod m hu) B M) :
    FaceMargin (f.sample z) P V := by
  have ht : -(2*β)*M < -β*M := by linarith only [mul_pos q.beta v.pos]
  have hc : Margin (v.sample z) P (-(2*β)*M) V := by
    refine v.main_margin g ht ?_
    intro j hj t ha hb
    exact h.early g j hj t ha (hb.trans (by
      linarith only [mul_le_mul_of_nonneg_left hl q.beta.le]))
  have h₀ : 0 < (2*β)/2 := by linarith only [q.beta]
  obtain ⟨g',hh⟩ := earlier_witness h₀ (by linarith only [hu]) (by ring) v hc
  exact f.terminal_faces g' hh

theorem GateState.early_reading (h : GateState W φ m B J V L M z) (hu : 2*β ≤ 1)
    (hl : L ≤ 2*M) (v : Gauge W φ m B M) (g : Gauge W φ m.half B M)
    (f : Gauge W φ (doubleMethod m hu) B M) (hd : f.Ridge J R A)
    (ht : Tie (f.sample z) P) (hr : 9*V/2+1 < R) : |f.stopped R A z| < R := by
  have hs : Trajectory.Body.Safe (2*β) J M z := ⟨h.safe.toInside,h.safe.bound,
    h.safe.clock.trans (by linarith only [q.beta]),h.safe.small⟩
  exact (h.earlier hu hl v g f).read ht (hd.radial _ hs) hd.positive hr (f.valid hs)

end Critical.Shield.Method.Vary
