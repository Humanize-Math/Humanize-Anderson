import PaperAlignment.VaryOriginControl
import PaperAlignment.VaryOriginDuo

/-! Simultaneous survival of any prescribed finite list of masses
can be tested on a single choice of a moving path. -/
noncomputable section
namespace Critical.Shield.Method.Vary.MatrixStart
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance varyOriginChooseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {x : ℕ → VaryEndpoint.Frame} {c : ℕ → ℝ} {Z : ℕ → ℕ → Record.Box}
  {C H₀ : ℝ} {rates : Contact.Rates} {e : TailRange}

variable {ν : Law} [StandardBorelSpace Ω] [Nonempty Ω]

def OneRecord (v : Chart) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (d : LocalPlan (v.rate/2)) {s : Plan d.s.β} (m : Method s.setup)
    (B : ℝ) (b : MassBox φ) (k : ℕ)
    (J A H α : ℝ) (r : Rules) (x : ℕ → VaryEndpoint.Frame) (c : ℕ → ℝ)
    (Z : ℕ → ℕ → Record.Box) : Prop :=
  ∃ D : ℝ, RouteDirect φ W m B b k J A H r x c Z ∧ RouteApprox φ W x c Z α r D ∧
    ∀ᶠ j in atTop, ∀ᶠ n in atTop,
      v.Started φ W d B s m ((3/2)*b.B) (v.point (j+1) (Z n (j+1))) j ∧
      v.LowError φ W d B s m (Z n) j ∧ v.WindowFacts φ W d B s m (Z n) j

theorem duo_survive (v : Chart) (d : LocalPlan (v.rate/2))
    {s : Plan d.s.β} {m : Method s.setup}
    (hw : VaryEndpoint.Window atTop u (fun n => (x n).i) (fun n => (x n).G))
    (hν : Tendsto (fun n => (x n).law φ W (c n)) atTop (𝓝 ν)) (hpos : 0 < Critical.score ν)
    {c' : ℕ → ℝ} {ν' : Law}
    (hν' : Tendsto (fun n => (x n).law φ W (c' n)) atTop (𝓝 ν')) (hpos' : 0 < Critical.score ν')
    (hα : 0 < α) (hα' : 20*α ≤ 1) (hu : d.s.β ≤ 1/100000000)
    (hd : d.s.β ≤ 10*s.δ) (hδ : s.δ ≤ d.s.β) (hh : 103 < m.H)
    (g : Alarm.Family m) (hready : m.ReadyBasis φ (2+1) B)
    (hT : TalentiSharpSobolev4)
    (hfixed : FixedRange φ W d 2 B)
    (hexit : ExitRange φ W (d.s.β/2/2) B)
    (hquart : ∀ J : ℝ, ∃ e : TailRange, PeelControl W φ s.half.half m.half.half 2 B J rates e ∧
      ∀ K : ℝ, 1 < (d.s.β/2/2/6)^(1/4:ℝ)*K →
        PrefixMode W φ s.half.half m.half.half 2 B J K rates)
    (hscan : Outer.threshold φ + 1 ≤ b.M ∧ Batch.ScanSize φ d.s.β rates b.B)
    (hJ : b.M < J) (hA : 6*b.B ≤ A)
    (data : Tilt.Data W φ m 2 B J (4*(2*b.B)) rates e (|m.badRate|+12))
    (hl : LensWindow W φ m B J b.B α r)
    (hg : ∀ᶠ N in atTop, GateStage W φ m B J b.B A (4+2*|u|) N r)
    (hwalk : ∀ᶠ k in atTop, ∀ᶠ n in atTop,
      ∃ p : Walk W m B (x n) b k, p.Control J A (|u|+1) r)
    (hL : v.L = 2) (hM : ∀ j, v.M j = d.s.absolute j s.δ)
    (hσ : 0 < v.massRate) (hρ : 8*(2*v.massRate) < r.c)
    (hβ : 8*(2*v.massRate) < d.s.β/120) :
    ∀ᶠ k in atTop, ∃ Z Z' : ℕ → ℕ → Record.Box,
      Duo v φ W d m B b k J A (|u|+1) r x c c' Z Z' ∧
      OneRecord v φ W d m B b k J A (|u|+1) α r x c Z ∧
      OneRecord v φ W d m B b k J A (|u|+1) α r x c' Z' := by
  have hc := route_universal v d (c:=c) hw hν hpos hα hα' hu hd hδ hh g hready hT
    hfixed hexit hquart hscan hJ hA data hl hg hL hM hσ hρ hβ
  have hc' := route_universal v d (c:=c') hw hν' hpos' hα hα' hu hd hδ hh g hready hT
    hfixed hexit hquart hscan hJ hA data hl hg hL hM hσ hρ hβ
  filter_upwards [hwalk,hc,hc'] with k hk ⟨h₁,h₂⟩ ⟨h₃,h₄⟩
  obtain ⟨Z,Z',hZ⟩ := duo_choice v d hk h₁ h₃
  exact ⟨Z,Z',hZ,h₂ _ hZ.each.1,h₄ _ hZ.each.2⟩

end Critical.Shield.Method.Vary.MatrixStart
