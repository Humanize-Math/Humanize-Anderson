import Critical.TransitArcSwitchCovered

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcSwitchReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open TwoLoop.Return LinearFlow


open Reset
variable {η C D E : ℝ} {x : State}
local notation "c₀" => Contact (Space Ω) β

def SwitchRows (s : Gauge W φ m B A) (v : Gauge W φ m B M) (x : State)
    (y η C D : ℝ) : Prop :=
  (∀ a : c₀, Solution (s.rolling M x) (s.grid.firstFace y) y a →
    SwitchMoment P a (s.rolling M x).τ y M η C D) ∧
  (∀ b : c₀, Solution (v.sample x) (v.grid.firstFace y) y b →
    SwitchMoment P b (v.sample x).τ y M η C D)

/-- The two columns are tested at exactly the same physical input, with
no analytic estimate for the difference between the two runs assumed. -/
def SwitchTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N γ C D : ℝ) : Prop :=
  ∀ {A M : ℝ}, M ∈ Icc (N/2) (4*N) → M = (⌊A⌋₊:ℝ)+1 →
    ∀ (s : Gauge W φ m B A) (v : Gauge W φ m B M) {x : State},
    Trajectory.Body.Safe β J M x → Through (v.sample x) P (-γ*N) R →
    s.Shot (-γ*N) → v.Shot (-γ*N) → SwitchRows s v x (-γ*N) (γ/2) C D

theorem switch_compare (v : Gauge W φ m B M)
    (hh : M = -w.1) (he : M = (⌊A⌋₊:ℝ)+1)
    (hx : Trajectory.Body.Safe β J M w.2.1) (hw : s.Room w)
    (hv : v.Room (-M,w.2.1,0)) (p : s.Shot y) (p' : v.Shot y)
    (hd : Through (v.sample w.2.1) P y R) (hy : y ≤ -β*M) (ht : y ≤ -(η*M)/2)
    (hc : SwitchCovered W φ m B J R A) (hm : ModeTransfer P m M η C)
    (hf : SwitchRows s v w.2.1 y η C D)
    (hk : Meter.AbsoluteCost N D (2*Real.exp (-(η*M)/60)) E) :
    Meter.LowChange ν₀ N (fun k => p.harmonic k w)
      (fun k => p'.harmonic k (-M,w.2.1,0)) E := by
  have hl := (Nat.lt_floor_add_one A).le.trans_eq he.symm
  obtain ⟨a,ha⟩ := rolling_solution s hx hl he.le p.bound p.arc
  have hb' := p'.sample_face w.2.1
  obtain ⟨b,hb⟩ := actual_on v hx hb'
  obtain ⟨hn,h₁⟩ := p.rolling_law hw hh hl ha
  have h₂ := p'.nominal_law hv hb
  obtain ⟨hp,hp'⟩ := hc he hy hx s v p p' hd
  obtain ⟨_,hs,hs'⟩ := clocks s v w.2.1 hl he.le
  have ha' : Face (s.rolling M w.2.1) y (s.grid.firstFace y) := ⟨p.bound,p.arc⟩
  exact low_of_law h₁ h₂ (hm (rolling_schedule s _ hl he.le) (actual_schedule v _)
    hs hs' ha' hb' ha hb hn hp hp' ht (hf.1 a ha) (hf.2 b hb) hk)

end Gauge
end Critical.Shield.Method.Vary
