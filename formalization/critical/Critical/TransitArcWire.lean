import Critical.TransitArcBudget

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitArcWireInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {k : ℕ} {b : MassBox φ}
  (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)
  (z : Transit) {i : Cutoff} {j : ℕ} {x : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

open Trajectory (StripChain)
variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}
  {F : ℝ → State → Fast} {M N H V : ℝ}

open Trajectory (Slot StripField activeStrip NearLip Ray direction)
local notation "Input" => ℝ × State × State

def LocalSpan (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (B J V : ℝ)
    (r : Rules) (N : ℝ) (F : ℝ → State → Fast) (E : ℝ) : Prop :=
  ∀ {L M : ℝ}, N/2 ≤ M → M ≤ L → L ≤ 2*M → L ≤ 4*N →
    ∀ n : ℕ, activeStrip M n →
    ∃ G : Input → Fast,
    ∀ {a b : ℝ}, -L ≤ a → b ≤ -M → a < b → Slot n a b →
    ∀ w : Input, w.1 ∈ Icc a b →
      GateState W φ m B J V L (-a) w.2.2 → GateState W φ m B J V L (-w.1) w.2.1 →
      dist (kinetic w.2.1) (kinetic w.2.2) ≤ (1/(n:ℝ)^4)/2 →
      dist (G w) (F (-w.1) w.2.1) ≤ E ∧ ContinuousAt G w ∧
        (w.1 ∈ Ioo a b → NearLip G w ∧
          ∀ v : StripField State, v.Smooth → (r.tests M n).Works (r.domain M n) v →
            Ray G w (direction (v.joint w)) E)

theorem local_span (m : Method s.setup) (r : Rules) (hκ : 0 < κ) :
    ∀ᶠ N in atTop, ∀ {F : ℝ → State → Fast},
      LocalSpan W φ m B J V r N F (localPrice κ N) →
        Span W φ m B J V r N F (allowance κ N) := by
  filter_upwards [local_budget hκ r.K,eventually_ge_atTop (1:ℝ)] with N hp hn
  intro F h L M hm hl hL hu p x hc hs j hj t ht
  have he : 0 ≤ localPrice κ N := (Real.exp_pos _).le
  have hh (i : ℕ) (hi : i < p.n) (hi' : p.time i < p.time (i+1)) :
      p.LocalReading x i F (localPrice κ N) (localPrice κ N) := by
    obtain ⟨n,hslot,hv,hw,hd⟩ := hc.2.2 i hi
    have h₀ : -L ≤ p.time i := p.start.ge.trans (p.order (Nat.zero_le i))
    have h₁ := (p.order (show i+1 ≤ p.n from hi)).trans_eq p.stop
    have hact : activeStrip M n := by
      obtain ⟨ha,hb⟩ := hslot.strip
      constructor <;> linarith only [ha,hb,h₀,h₁,hL,hi',hm,hn]
    obtain ⟨G,hg⟩ := h hm hl hL hu n hact
    have h₂ := hs i hi _ (left_mem_Icc.mpr (p.le i))
    rw [p.left] at h₂
    refine ⟨G,?_⟩
    intro u hu'
    obtain ⟨h₃,h₄,h₅⟩ := hg h₀ h₁ hi' hslot (p.frame x i u) hu'
      h₂ (hs i hi u hu') (hd x u hu')
    exact ⟨h₃,h₄,fun ht => ⟨(h₅ ht).1,(h₅ ht).2 _ hv hw⟩⟩
  have hb := Trajectory.StripChain.reading_cost hh he he hj ht
  rw [neg_neg] at hb
  exact hb.trans (hp hm hl hu (hc.2.1 x).count)

end Batch
end Critical.Shield.Method.Vary
