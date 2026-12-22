import PaperAlignment.VaryEndpointRouteSync

/-! Two starting masses observed on the very same controlled walk. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance varyOriginDuoFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {N K B J : ℝ}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath Shooting

open Trajectory (Rules)
open Reset (IncomingFacts)
variable {f : VaryEndpoint.Frame} {b : MassBox φ}
  {A H R : ℝ} {k n : ℕ} {r : Rules}


variable {α T : ℝ} {ι : Type*} {l : Filter ι} {x : ι → VaryEndpoint.Frame} {u : ℝ}
  {w : PAM4D.Grid 4 → ℂ} {ε : ℝ}


open Trajectory (Chart)
open Trajectory.Chart
variable {v : Chart} {d : LocalPlan (v.rate/2)} {s : Plan d.s.β} {m : Method s.setup}
  {j : ℕ} {z : ℝ}

def Duo (v : Chart) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (d : LocalPlan (v.rate/2)) {s : Plan d.s.β} (m : Method s.setup)
    (B : ℝ) (b : MassBox φ) (k : ℕ)
    (J A H : ℝ) (r : Rules) (x : ℕ → VaryEndpoint.Frame) (c c' : ℕ → ℝ)
    (Z Z' : ℕ → ℕ → Record.Box) : Prop :=
  ∀ᶠ n in atTop, ∃ p : Walk W m B (x n) b k,
    p.Control J A H r ∧ (p.plan A).Safe (c n) ∧ (p.plan A).Safe (c' n) ∧
    Z n = p.routeStamp v d (c n) ∧ Z' n = p.routeStamp v d (c' n)

variable {x : ℕ → VaryEndpoint.Frame} {c : ℕ → ℝ} {Z : ℕ → ℕ → Record.Box}


def duoV (v : Chart) (x : ℕ → VaryEndpoint.Frame) (c c' : ℕ → ℝ)
    (Z Z' : ℕ → ℕ → Record.Box) (n j : ℕ) :=
  if j < (x n).i.last then (Z' n j).reading (v.M j) - (Z n j).reading (v.M j)
  else (c' n-c n)/(x n).i.width

def DuoSteps (v : Chart) (x : ℕ → VaryEndpoint.Frame) (c c' : ℕ → ℝ)
    (Z Z' : ℕ → ℕ → Record.Box) : Prop :=
  ∃ C η ρ : ℝ, 0 < C ∧ 0 < η ∧ 0 < ρ ∧
    ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ l, j ≤ l → l < (x n).i.last →
      |duoV v x c c' Z Z' n l - duoV v x c c' Z Z' n (l+1)| ≤
        C * Critical.scale l ^ (-η) * |duoV v x c c' Z Z' n (l+1)| +
          C * Real.exp (-ρ*Critical.scale l)

variable {c' : ℕ → ℝ} {Z' : ℕ → ℕ → Record.Box}

theorem Duo.each (h : Duo v φ W d m B b k J A H r x c c' Z Z') :
    RouteSync v φ W d m B b k J A H r x c Z ∧
      RouteSync v φ W d m B b k J A H r x c' Z' := by
  constructor
  · filter_upwards [h] with n ⟨p,hp,hc,_,he,_⟩
    exact ⟨p,hp,hc,he⟩
  filter_upwards [h] with n ⟨p,hp,_,hc,_,he⟩
  exact ⟨p,hp,hc,he⟩

theorem duo_choice (v : Chart) (d : LocalPlan (v.rate/2))
    {s : Plan d.s.β} {m : Method s.setup}
    (hw : ∀ᶠ n in atTop, ∃ p : Walk W m B (x n) b k, p.Control J A H r)
    (hc : ∀ᶠ n in atTop, ∀ p : Walk W m B (x n) b k,
      p.Control J A H r → (p.plan A).Safe (c n))
    (hc' : ∀ᶠ n in atTop, ∀ p : Walk W m B (x n) b k,
      p.Control J A H r → (p.plan A).Safe (c' n)) :
    ∃ Z Z', Duo v φ W d m B b k J A H r x c c' Z Z' := by
  classical
  let L (n : ℕ) := ∃ p : Walk W m B (x n) b k, p.Control J A H r
  let F (z : ℕ → ℝ) (n : ℕ) :=
    if h : L n then h.choose.routeStamp v d (z n) else fun _ => Record.Box.origin
  refine ⟨F c,F c',?_⟩
  filter_upwards [hw,hc,hc'] with n hn h₁ h₂
  change L n at hn
  exact ⟨hn.choose,hn.choose_spec,h₁ _ hn.choose_spec,h₂ _ hn.choose_spec,
    dif_pos hn,dif_pos hn⟩

end Critical.Shield.Method.Vary.MatrixStart
