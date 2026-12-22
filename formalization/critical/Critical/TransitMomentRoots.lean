import Critical.TransitMomentFlight
import Critical.TransitWideProof

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitMomentRootsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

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

variable {f : ℕ} {len : ℕ → ℕ} {δ c α : ℝ}

namespace Gauge

def FirstRoots (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (B J R N C : ℝ) (hu : β ≤ 1/100000000) : Prop :=
  ∀ {A θ : ℝ} (s : Gauge W φ m B A) {w : Input} (hw : ∀ᶠ u in 𝓝 w, s.Room u),
    w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
    Regime C N θ → ∀ (p : Fit N A θ), 0 < w.2.1.2.1 → w.2.1.2.1^2*N ≤ 64 →
    ∀ e : Bounds,
      let T := s.measurements p hu hw e
      let g := w.2.1.2.1
      ∃ a b, Matched (T.m 0) (T.b 0) C (leading w.2.1) N g a b ∧
        |a| ≤ 2*C*(Tangent.Radii.amplitude N A θ (-w.1) g)^2 ∧
        s.initialSpectrum p hu hw (1,a,b,0) 0 = 0 ∧
        |(Tangent.Radii.radius N A θ 0)^2*initialMode φ w N A θ b 0-a| ≤ g^2*N^(-1/50:ℝ)

theorem first_roots (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (J : ℝ) (hu : β ≤ 1/100000000)
    (hC : 1 ≤ C) (hv : ∀ᶠ N in atTop, Tangent.Origin.Window φ J C N)
    (hs : ∀ᶠ N in atTop, StrongSafe W φ m B J R N) (hm : m.Profiles) :
    ∀ᶠ N in atTop, FirstRoots W φ m B J R N C hu := by
  have hc := zero_le_one.trans hC
  filter_upwards [hv,hs,vary_inputs W φ m hm B J hu hc,read_cost W φ m hm B J hu,
    base_window φ β J,mode_window φ hc,first_mass W φ m B J hu,
    eventually_ge_atTop (100:ℝ)] with N hv hs hf ht hx hy hm hn
  intro A θ s w hw hp htp h p hg hq e T g
  obtain ⟨hstart,hfail⟩ := hs s hw hp htp p
  have hvar := hf hw p hp hg hq hstart hfail e
  have hi : s.WickInputs p hu hw e C := by
    intro hQ
    refine ⟨(hvar hQ).first,?_⟩
    intro a b h₁ h₂ h₃
    obtain ⟨hh₀,hh'⟩ := (hvar hQ).second a b h₁ h₂ h₃
    exact ⟨hh₀,ht s hw p hp hstart hQ a b,hh'⟩
  have hsafe : JetSafe W φ m B J R N := hs.jet
  have hh := (hsafe.field hn s hw hp htp p).2
  obtain ⟨h₁,_,_⟩ := hm s hw p hp hq hstart hh e
  have hi' : s.SampleInputs p hu hw e C := fun hQ =>
    ⟨h₁,(hi hQ).first,(hi hQ).second⟩
  have he := s.sample_remainders p hu hw e hp hx hv hg hq hi'
  have hl := Plate.matching hp hv hu p hg hq he
  obtain ⟨h₁,h₂⟩ := Plate.limits hp s.pos.le
  have hd := (leading_le hp.2.2 (by linarith only [hu]) (s.pos.trans_le h₁)).2.trans hC
  have hest := hl.estimates hd (h.short_bound p h₁ h₂ hq)
  obtain ⟨a,b,hf,_⟩ := hest.solve (zero_le_one.trans h.ready.large) hg (Shooting.tolerance h)
  have ha := hl.localized hf.slope hf.mass
  exact ⟨a,b,hf,ha,s.matched_mass p hu hw e hp hy hv hg hq he ha hf.slope hf.mass⟩

end Gauge

end Critical.Shield.Method.Vary
