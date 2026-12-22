import Critical.OriginJetTotal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iniKineticLengthInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Tangent.Origin TwoLoop.Physical

namespace Gauge




local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

def LengthAt (Λ : ℝ) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J C N : ℝ)
    (hu : β ≤ 1/100000000) : Prop :=
  ∀ {A θ : ℝ} (s : Gauge W φ m B A) {w : Input} (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (p : Fit N A θ), w ∈ Plate β J A → w.2.1.2.1^2*N ≤ 64 →
    let j := s.grid.firstFace (Real.log (Tangent.Radii.radius N A θ 0))
    let h := hw.self_of_nhds
    let g := w.2.1.2.1
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-A) →
    ∀ (e : Bounds) (a b : ℝ),
      |a| ≤ 2*C*(Tangent.Radii.amplitude N A θ (-w.1) g)^2 →
      |b| ≤ (2+C)*(g^2)^2 →
      ‖(s.measurements p hu hw e).z 0 (1,a,b,0)‖ ≤
        Λ*g*(g*N^(-1/50:ℝ))/2

theorem length_constant (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) (hc : 0 ≤ C)
    (hu : β ≤ 1/100000000) :
    ∀ᶠ Λ : ℝ in atTop, ∀ᶠ N in atTop, LengthAt Λ W φ m B J C N hu := by
  obtain ⟨K,-,hK⟩ := kinetic_modes φ hc
  filter_upwards [eventually_ge_atTop (2*(K+6))] with Λ hα
  filter_upwards [length_remainder W φ m B J hu,scalar_small W φ m B J hu,
    noise_column W φ m B J q.beta hu,hK,grows.eventually (eventually_ge_atTop (16:ℝ)),
    grows.eventually (eventually_ge_atTop (Real.exp 1)),
    grows.eventually (eventually_ge_atTop (2*C+2))] with N h₁ h₂ h₃ h₄ hx he hC
  intro A θ s w hw p hp hq j h g ha hv e a b hl hb
  have hg : 0 < w.2.1.2.1 := (values h.pos w.2.1 h.inside).2.1 ▸ h.data.g_positive
  have hn := zero_lt_one.trans p.positive
  obtain ⟨hA,hA'⟩ := Plate.limits hp s.pos.le
  have hQ : matrixCube (G w.2.1) (2/Real.sqrt N) := by
    apply Trajectory.Body.cube
    exact hp.2.2.small.trans ((one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn)
      (Real.sqrt_le_sqrt (p.low.trans hA))).trans
      (div_le_div_of_nonneg_right one_le_two (Real.sqrt_nonneg _)))
  have hy : ‖Match.project (initialMode φ w N A θ 0)‖ ≤ K*g^2*N^(-1/50:ℝ) := by
    have hh := (h₄ p hA hA' hg hq hQ (w:=0) (by rw [abs_zero]; positivity)).2.2
    have hs : Real.exp (-(-w.1))*stretch N A θ (-w.1) = Tangent.Radii.radius N A θ 0 := by
      rw [stretch,mul_div_cancel₀ _ (Real.exp_pos _).ne']
    rw [hs,neg_neg] at hh
    exact hh
  have hi := h₁ s hw p hp ha hv
  rw [map_sub] at hi
  have hj : ‖(s.measurements p hu hw e).z 0 (1,0,0,0) -
      Match.project (initialMode φ w N A θ 0)‖ ≤ root N^(-104:ℤ) := by
    rw [s.measure_matrix p hu hw e (Nat.zero_le _)]
    exact hi
  refine (vector_total (a:=a) (b:=b) hg hj hy (h₂ s hw p hp hq ha e)
    (h₃ s hw p hp hq ha e)).trans ?_
  rw [← Tangent.Origin.square hn]
  exact absorb_jet_error hc hC hα (small p hA hA' hx he hg hq) (inverse_strength hp p hg) hl hb

end Gauge
end Critical.Shield.Method.Vary
