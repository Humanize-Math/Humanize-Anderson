import Critical.OriginSlopeSample

/-! Initial control for the same readings used in the terminal equations. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pivotSlopeReadyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {hu : β ≤ 1/100000000}

def SlopeReady (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C : ℝ)
    (hu : β ≤ 1/100000000) : Prop :=
  ∀ {A θ : ℝ} {w : Input} (s : Gauge W φ m B A)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u), w ∈ Plate β J A →
    Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
    ∀ (h : Regime C N θ) (p : Fit N A θ) (hg : 0 < w.2.1.2.1)
      (hq : w.2.1.2.1^2*N ≤ 64) (e : Bounds) (a b : ℝ),
      let g := w.2.1.2.1
      let T := s.measurements p hu hw e
      let z := h.geometry p hg hq
      Matched (T.m 0) (T.b 0) C (leading w.2.1) N g a b →
      |a| ≤ 2*C*(Tangent.Radii.amplitude N A θ (-w.1) g)^2 →
      e.SlopeInputs N g C a b → T.Initial (z.budget h.ready) z.size a b

theorem slope_ready (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (J : ℝ) (hu : β ≤ 1/100000000)
    (hC : 24 ≤ C) (hv : ∀ᶠ N in atTop, Tangent.Origin.Window φ J C N)
    (hs : ∀ᶠ N in atTop, StrongSafe W φ m B J R N) (hm : m.Profiles) :
    ∀ᶠ N in atTop, SlopeReady W φ m B J R N C hu := by
  filter_upwards [hv,hs,base_window φ β J,first_columns W φ m hm B J hu,
    matrix_covariance_column W φ m hm B J hu,first_mass W φ m B J hu,
    first_three W φ m B J hu,first_length W φ m B J (by linarith only [hC] : 0 ≤ C) hu,
    eventually_ge_atTop (100:ℝ)] with N hv hsafe hx hcol hmat hm hh hl hn
  intro A θ w s hw hp htp h p hg hq e a b g T z hs ha h₈
  obtain ⟨hl₀,hc₀⟩ := hsafe s hw hp htp p
  obtain ⟨hi₀,hj⟩ := hcol hw p hp hx hv hg hq hl₀ hc₀ e
  have hk₀ := hmat hw p hp hx hv hg hq hl₀ hc₀ e
  obtain ⟨hact,hcost⟩ := hsafe.jet s hw hp htp p
  have hsafe' : JetSafe W φ m B J R N := hsafe.jet
  have hc := (hsafe'.field hn s hw hp htp p).2
  obtain ⟨h₁,h₂,h₃⟩ := hm s hw p hp hq hact hc e
  obtain ⟨hd,hf,hℓ,hm₁,hm₂,hm₃,hm₄⟩ := h₈
  have hi := hi₀.trans (mul_le_mul_of_nonneg_right hC (sq_nonneg _))
  have hk := fun H => (hk₀ H).trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (sq_nonneg _) (by linarith only [hC] : 1 ≤ C)) (norm_nonneg _))
  have h₇ := zero_lt_one.trans p.positive
  have hn' : 0 ≤ w.2.1.2.1*N^(-1/50:ℝ) := by positivity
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


end Gauge
end Critical.Shield.Method.Vary
