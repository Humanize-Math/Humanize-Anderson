import PaperAlignment.VaryEndpointLaunch
import Critical.StripBegin
import Critical.StripProduce

/-! Synchronize a surviving anisotropic initial reading with an
outgoing gauge and propagate the complete physical body on the
existing ODE chains. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance endpointWalkFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 660000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Shooting
private theorem sampled_eq (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (m : Method q.setup) (B : ℝ)
    (p p' : Record.Point N 2)
    (r : Mesh q.setup N (micro (2+1) B p.i))
    (r' : Mesh q.setup N (micro (2+1) B p'.i))
    (h : Start φ (Seed.copy W 0) q.setup (2+1) B N p.i)
    (h' : Start φ (Seed.copy W 0) q.setup (2+1) B N p'.i)
    (hi : p.i = p'.i) (hg : p.G = p'.G) (hk : r.k = r'.k) (ht : r.t = r'.t) (c : ℝ) :
    course W φ q m p r h c = course W φ q m p' r' h' c := by
  cases p
  cases p'
  cases hi
  cases hg
  cases r
  cases r'
  cases hk
  cases ht
  rfl


variable {f : VaryEndpoint.Frame} {b : MassBox φ} {t : Sweep W f.initial b}
  {A : ℝ} {k n : ℕ}

def Begins (t : Sweep W f.initial b) (m : Method q.setup) (B J : ℝ) : Prop :=
  ∃ s : Gauge W φ m B f.i.length, ∀ c ∈ points (b.ends f.i), |t.F c| ≤ b.B →
    Depart s (f.body c) J b.B (-β*f.i.length) (t.F c) (s.sample (f.body c)).r.k

theorem Sweep.Measured.begins (ht : t.Measured m B J A)
    (hs : Nonempty (Gauge W φ m B f.i.length))
    (hv : ∀ c ∈ points (b.ends f.i), Trajectory.Body.Safe β J f.i.length (f.body c)) :
    Begins t m B J := by
  obtain ⟨r,h,he⟩ := ht
  obtain ⟨v,hv'⟩ := hs.some.adjust f.initial r
  refine ⟨v,?_⟩
  intro c hc hu
  have h₀ := hv c hc
  refine v.depart h₀ ?_ hu
  have heq : v.sample (f.body c) = course W φ q m f.initial r h c := by
    obtain ⟨hz,_,hG⟩ := values v.pos _ h₀.toInside
    rw [Gauge.sample,hz]
    exact sampled_eq W φ q m B (record v.pos (f.body c)) f.initial (v.mesh (f.body c))
      r (v.start (f.body c)) h (f.cut h₀.toInside)
      (hG.trans (f.body_matrix c)) (hv' (f.body c)).1 (hv' (f.body c)).2 c
  rw [heq]
  exact (he c hc).2.2 hu

structure Walk (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {φ : UnitTorusMollifier} (m : Method q.setup) (B : ℝ)
    (f : VaryEndpoint.Frame) (b : MassBox φ) (k : ℕ) where
  start : Sweep W f.initial b
  run : Descent W φ m B f.i k

namespace Walk
variable (p : Walk W m B f b k)

def state : ℕ → ℝ → State
  | 0 => f.body
  | n+1 => p.run.send n ∘ state n

theorem next (h : n < f.i.last+1-k) (z : ℝ) :
    p.state (n+1) z = (p.run.chain n h).node (p.state n z) (p.run.chain n h).n := by
  rw [state,Function.comp_apply,Descent.send,dif_pos h]

theorem continuous (n : ℕ) : Continuous (p.state n) := by
  induction n with
  | zero => rw [state]; exact f.body_cont
  | succ n ih =>
    rw [state]
    have hc : Continuous (p.run.send n) := by
      unfold Descent.send
      by_cases h : n < f.i.last+1-k
      · simp only [dif_pos h]
        exact (p.run.chain n h).node_cont _
      · simp only [dif_neg h]
        exact continuous_id
    exact hc.comp ih

def obs (n : ℕ) : ℝ → Course (Space Ω) m :=
  if h : n < f.i.last+1-k then (p.run.gauge n h).sample ∘ p.state (n+1)
  else p.run.extra.sample ∘ p.state (n+1)

theorem at_step (h : n < f.i.last+1-k) :
    p.obs n = (p.run.gauge n h).sample ∘ p.state (n+1) := by
  rw [obs,dif_pos h]

theorem times (h : n < f.i.last+1-k) (z : ℝ) :
    (p.obs n z).i.length = f.i.stopLength (n+1) := by
  rw [p.at_step h]
  exact (p.run.gauge n h).at_length _

def plan (A : ℝ) : Trajectory.Plan where
  B := b.B
  I := b.ends f.i
  k := f.i.last+1-k
  F
    | 0 => p.start.F
    | n+1 => fun z => reading (p.obs n z) P b.B A

end Walk
end Critical.Shield.Method.Vary.MatrixStart
