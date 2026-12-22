import PaperAlignment.InitialRoots
import PaperAlignment.InitialBoard
import PaperAlignment.InitialInequality
import PaperAlignment.InitialLength

/-! Initial directions. The threshold may depend on the requested
accuracy ε, while C and Λ do not. No power or logarithmic loss in Λ. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance initMainFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2650000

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

variable [StandardBorelSpace Ω] [Nonempty Ω] {f : ℕ} {len : ℕ → ℕ} {δ c α : ℝ}

namespace Gauge
open TwoLoop.Return.Difference

open Tangent.Origin

def Board.initialDirections (d : Board s w N θ M) (C Λ ε : ℝ) : Prop :=
  let e := d.price d.cumulant d.fourth
  let T := s.measurements d.fit d.small d.room e
  let g := w.2.1.2.1
  let s₀ := Tangent.Radii.radius N A θ 0
  let ℓ := s₀ / Real.exp w.1
  ∃ a b : ℝ,
    s₀^2*|a| ≤ 2*C*(g*ℓ^2)^2 ∧
    |b+leading w.2.1*(g^2)^2| ≤ C*(g^2)^2*N^(-1/50:ℝ) ∧
    T.m 0 (1,s₀^2*a,b,0) = 0 ∧ T.b 0 (1,s₀^2*a,b,0) = 0 ∧
    initialData T (s₀^2*a) b C g (g*N^(-1/50:ℝ)) ε Λ ∧
    Shooting.trialRows T (s₀^2*a) b g (ε/2) ∧
    ∀ a' b', T.m 0 (1,s₀^2*a',b',0) = 0 → T.b 0 (1,s₀^2*a',b',0) = 0 →
      a' = a ∧ b' = b

theorem initial_directions (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hm : m.Profiles)
    (B J R : ℝ) (hu : β ≤ 1/100000000)
    (hs : ∀ᶠ N in atTop, StrongSafe W φ m B J R N) :
    ∀ᶠ C in atTop, ∀ᶠ Λ in atTop, ∀ ε > 0, ∀ᶠ N in atTop,
    ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input} {M : ℝ} (d : Board s w N θ M),
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      Regime C N θ → d.initialDirections C Λ ε := by
  obtain ⟨D,_,hb⟩ := board_rates W φ m hm B J hu
  filter_upwards [eventually_ge_atTop (24:ℝ),eventually_ge_atTop D,Tangent.Origin.window φ]
    with C hc hd hv
  have hc' : 1 ≤ C := by linarith
  filter_upwards [hb hd,length_constant W φ m B J (zero_le_one.trans hc') hu] with Λ hz hl
  intro ε he
  filter_upwards [hs,hz ε he,hl,initial_rows W φ m hm B J hu (half_pos he),
    unique_roots W φ m J hu hc' (hv J) hs hm] with N hf h₀ h₁ h₂ h₃
  intro A θ s w M d hp hy h
  let e := d.price d.cumulant d.fourth
  let g := w.2.1.2.1
  let H := d.room.self_of_nhds
  have hG : H.data.g = g := (values H.pos w.2.1 H.inside).2.1
  have hg : 0 < g := hG ▸ H.data.g_positive
  have hq : g^2*N ≤ 64 := by
    rw [← hG]
    exact (mul_le_mul_of_nonneg_left d.fit.low (sq_nonneg _)).trans
      ((le_div_iff₀ s.pos).mp (H.plate_strength hp d.fit).2.1)
  obtain ⟨ha,hE⟩ := hf s d.room hp hy d.fit
  obtain ⟨a,b,hf',ha',huniq⟩ := h₃ s d.room hp hy h d.fit hg hq e
  obtain ⟨hd,hf₀,hu₀⟩ := (h₀ hf d hp hy hg).2 a b ha' hf'.slope
  have hz₀ := h₁ s d.room d.fit hp hq ha
    (hE.trans (Real.exp_le_exp.mpr (by linarith only [s.pos]))) e a b ha' hf'.slope
  obtain ⟨hs₀,hm₁,hm₂,hm₃⟩ := h₂ s d.room d.fit hp hg hq ha hE e
  let s₀ := Tangent.Radii.radius N A θ 0
  have hpos : 0 < s₀^2 := sq_pos_of_pos (d.fit.pos (Nat.zero_le _))
  have hz' : s₀^2*(a/s₀^2) = a := by field_simp
  refine ⟨a/s₀^2,b,?_⟩
  rw [hz']
  refine ⟨?_,hf'.drift,hf'.mass,hf'.variance,?_⟩
  · rw [abs_div,abs_of_pos hpos,mul_div_cancel₀ _ hpos.ne']
    simpa only [Tangent.Radii.amplitude,Tangent.Radii.stretch,neg_neg] using ha'
  have htrial := Shooting.all_trials (T := s.measurements d.fit d.small d.room e)
    hc he hf'.mass hf'.variance hs₀ hm₁ hm₂ hm₃ hz₀ hd hf₀ hu₀ hg
  refine ⟨htrial.1,htrial.2,?_⟩
  intro a' b' hm' hv'
  obtain ⟨h₄,h₅⟩ := huniq _ _ hm' hv'
  exact ⟨(eq_div_iff hpos.ne').mpr ((mul_comm _ _).trans h₄),h₅⟩

end Gauge
end Critical.Shield.Method.Vary
