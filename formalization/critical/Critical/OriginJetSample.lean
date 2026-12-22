import Critical.OriginPointSample
import Critical.OriginJetSafe
import Critical.OriginJetTotal

/-! Initial samples with all mean columns supplied by the actual
short-range field and the earlier mask estimates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originJetSampleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin



namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

open TwoLoop.Return

variable (s : Gauge W φ m B A) (p : Fit N A θ) (hu : β ≤ 1/100000000)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (e : Bounds)

def JetInputs (C a b : ℝ) : Prop :=
  let T := s.measurements p hu hw e
  let g := w.2.1.2.1
  let α := N^(1/2000:ℝ)
  let M := g*N^(-1/50:ℝ)
  |T.b 0 (0,1,0,0)| ≤ C*g^2 ∧
  |T.b 0 (0,0,g,0)-g| ≤ (1/20)*g ∧
  (∀ H, |T.b 0 (0,0,0,H)| ≤ C*g^2*‖H‖) ∧
  Columns (e.D 0) a b g (C*M) C ∧
  InitialCost (e.F 0) ∧
  e.F 0 (1,a,b,0) ≤ α*g*M/2 ∧
  e.F 0 (0,1,0,0) ≤ 3/100 ∧ e.F 0 (0,0,g,0) ≤ 3/100 ∧
  (∀ u, e.F 0 (0,0,0,u) ≤ 3/100*‖u‖) ∧
  Columns (e.U 0) a b g (α*g^3*M) (α*g^3)

end Gauge

namespace Shooting
variable (h : Regime C N θ) (p : Fit N A θ) (hu : β ≤ 1/100000000)
    (w : Input) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64)
    (s : Gauge W φ m B A) (hw : ∀ᶠ u in 𝓝 w, s.Room u)

def JetSampled (n : ℕ) (r : Rules) (R : ℝ) : Prop :=
  ∃ e : Gauge.Bounds,
    let g := w.2.1.2.1
    let d := Gauge.leading w.2.1
    let T := s.measurements p hu hw e
    let α := Tangent.Radii.amplitude N A θ (-w.1) g
    let z := h.geometry p hg hq
    s.WickInputs p hu hw e C ∧
    ∀ a b, Matched (T.m 0) (T.b 0) C d N g a b → |a| ≤ 2*C*α^2 →
      s.initialSpectrum p hu hw (1,a,b,0) 0 = 0 →
      |(Tangent.Radii.radius N A θ 0)^2*Gauge.initialMode φ w N A θ b 0-a| ≤ g^2*N^(-1/50:ℝ) →
      s.JetInputs p hu hw e C a b ∧ T.Iteration (z.budget h.ready) z.size a b ∧
      ∀ ρ : State, let x := Tangent.Match.trial a b g (1,ρ)
        let P := s.scheduled p hu (le_refl (Tangent.Radii.count N A θ))
        let F := P.spectrum hw.self_of_nhds hw (Tangent.Radii.radius N A θ 0) x
        F 0 = 0 →
        P.varianceRow hw.self_of_nhds hw (Tangent.Radii.radius N A θ 0) x = 0 →
        Tangent.Match.project F = 0 →
          EndTest s w n r N θ C d g R x (e.D (Tangent.Radii.count N A θ) x)


theorem jet_sampled (hp : w ∈ Gauge.Plate β J A) (hv : Tangent.Origin.Window φ J C N)
    (hx : Gauge.BaseWindow φ β J N) (hy : Gauge.ModeWindow φ C N)
    (hsafe : Gauge.JetSafe W φ m B J R N)
    (hh : Gauge.FirstThree W φ m B J N hu)
    (hm : Gauge.FirstMass W φ m B J N hu)
    (hl : Gauge.FirstLength W φ m B J C N hu)
    (hn : 100 ≤ N)
    (htp : Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R))
    (ht : JetSampled h p hu w hg hq s hw n r R) :
    Expanded h p hu w hg hq s hw n r R := by
  obtain ⟨e,hl₀,hb⟩ := ht
  obtain ⟨hact,hcost⟩ := hsafe s hw hp htp p
  have hc := (hsafe.field hn s hw hp htp p).2
  obtain ⟨h₁,h₂,h₃⟩ := hm s hw p hp hq hact hc e
  have hi : s.SampleInputs p hu hw e C := fun hQ =>
    ⟨h₁,(hl₀ hQ).first,(hl₀ hQ).second⟩
  have he := s.sample_remainders p hu hw e hp hx hv hg hq hi
  refine ⟨e,he,?_⟩
  intro a b hs ha
  obtain ⟨h₄,h₅⟩ := s.matched_mass p hu hw e hp hy hv hg hq he ha hs.slope hs.mass
  obtain ⟨⟨hi,hj,hk,hd,hf,hℓ,hm₁,hm₂,hm₃,hm₄⟩,h₆⟩ := hb a b hs ha h₄ h₅
  refine ⟨?_,h₆⟩
  have h₇ := zero_lt_one.trans p.positive
  have hn' : 0 ≤ w.2.1.2.1*N^(-1/50:ℝ) := by positivity
  let T := s.measurements p hu hw e
  have hpart : Partials (T.m 0) (T.b 0) C w.2.1.2.1 (1/20) := ⟨h₁,h₂,h₃,hi,hj,hk⟩
  refine initial_of_columns hn' hpart hd ?_ hm₄
  obtain ⟨h₀,h₀',h₀''⟩ := hh s hw p hp hq hact hc e
  refine ⟨mean_cost hf,?_,?_,?_,?_⟩
  · change ‖T.z 0 (1,a,b,0)-0‖ + e.F 0 (1,a,b,0) ≤
      N^(1/2000:ℝ)*w.2.1.2.1*(w.2.1.2.1*N^(-1/50:ℝ))
    rw [sub_zero]
    exact (add_le_add (hl s hw p hp hq hact hcost e a b ha hs.slope) hℓ).trans_eq
      (add_halves _)
  · change ‖T.z 0 (0,1,0,0)-0‖ + e.F 0 (0,1,0,0) ≤ 1/20
    rw [sub_zero]
    exact (add_le_add h₀ hm₁).trans_eq (by norm_num)
  · change ‖T.z 0 (0,0,w.2.1.2.1,0)-0‖ + e.F 0 (0,0,w.2.1.2.1,0) ≤ 1/20
    rw [sub_zero]
    exact (add_le_add h₀' hm₂).trans_eq (by norm_num)
  · intro u
    change ‖T.z 0 (0,0,0,u)-u‖ + e.F 0 (0,0,0,u) ≤ 1/20*‖u‖
    exact (add_le_add (h₀'' u) (hm₃ u)).trans_eq (by ring)

end Shooting

structure JetSampledTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C θ : ℝ) (r : Rules) (hu : β ≤ 1/100000000) : Prop where
  outside : ∀ n : ℕ, activeStrip N n → ∀ w ∈ stateBox n, ¬ActiveCenter W φ m B J R N n w →
    ∃ d ∈ velocities kinetic (moveCost r.K N r.δ), ∀ᶠ u in 𝓝[stateBox n] w, d ∈ (r.tests N n).good u
  inside : ∀ n : ℕ, activeStrip N n → ∀ w ∈ stateBox n, ActiveCenter W φ m B J R N n w →
    ∀ A, A = max N (n:ℝ) → ∀ s : Gauge W φ m B A, ⌊A⌋₊ = n →
      w ∈ Gauge.Plate β J A → -w.1 ≤ 2*N →
      dist (kinetic w.2.1) (kinetic w.2.2) ≤ (1/(n:ℝ)^4)/2 →
      ∀ hw : ∀ᶠ u in 𝓝 w, s.Room u,
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ (h : Regime C N θ) (p : Fit N A θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64),
        Shooting.JetSampled h p hu w hg hq s hw n r R


theorem JetSampledTests.expanded {hu : β ≤ 1/100000000}
    (ht : JetSampledTests W φ m B J R N C θ r hu) (hv : Tangent.Origin.Window φ J C N)
    (hx : Gauge.BaseWindow φ β J N) (hy' : Gauge.ModeWindow φ C N)
    (hsafe : Gauge.JetSafe W φ m B J R N)
    (hh' : Gauge.FirstThree W φ m B J N hu)
    (hm : Gauge.FirstMass W φ m B J N hu)
    (hl' : Gauge.FirstLength W φ m B J C N hu) (hn : 100 ≤ N) :
    ExpandedTests W φ m B J R N C θ r hu := by
  refine ⟨ht.outside,?_⟩
  intro n ha w hw h₀ A he s hf hh hl hd hr hy h p hg hq
  exact Shooting.jet_sampled h p hu w hg hq s hr hh hv hx hy' hsafe hh' hm hl' hn hy
    (ht.inside n ha w hw h₀ A he s hf hh hl hd hr hy h p hg hq)

theorem JetSampledTests.eventually_expanded {hu : β ≤ 1/100000000}
    (ht : ∀ᶠ N in atTop, JetSampledTests W φ m B J R N C θ r hu)
    (hc : 0 ≤ C) (hv : ∀ᶠ N in atTop, Tangent.Origin.Window φ J C N)
    (hs : ∀ᶠ N in atTop, Gauge.JetSafe W φ m B J R N) :
    ∀ᶠ N in atTop, ExpandedTests W φ m B J R N C θ r hu := by
  filter_upwards [ht,hv,Gauge.base_window φ β J,Gauge.mode_window φ hc,hs,
    Gauge.first_three W φ m B J hu,Gauge.first_mass W φ m B J hu,
    Gauge.first_length W φ m B J hc hu,eventually_ge_atTop (100:ℝ)] with N h h₀ h₁ h₂ h₃ h₄ h₅ h₆ hn
  exact h.expanded h₀ h₁ h₂ h₃ h₄ h₅ h₆ hn

end Critical.Shield.Method.Vary
