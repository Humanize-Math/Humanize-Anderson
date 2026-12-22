import PaperAlignment.InitialMass
import PaperAlignment.InitialVariance
import Critical.OriginSlopeReady

/-! Initial mass, covariance and matrix derivatives. The tolerance is
fixed before the length threshold and the point and the measurement. -/

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance initialRowsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000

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


theorem initial_rows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hm : m.Profiles)
    (B J : ℝ) (hu : β ≤ 1/100000000) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {w : Input} (s : Gauge W φ m B A)
      (hw : ∀ᶠ u in 𝓝 w, s.Room u) (p : Fit N A θ),
    w ∈ Plate β J A → 0 < w.2.1.2.1 → w.2.1.2.1^2*N ≤ 64 →
    let h := hw.self_of_nhds
    let j := s.grid.firstFace (Real.log (Tangent.Radii.radius N A θ 0))
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-100*A) →
    ∀ e : Bounds,
      let T := s.measurements p hu hw e
      let g := w.2.1.2.1
      Partials (T.m 0) (T.b 0) 24 g ε ∧
      ‖T.z 0 (0,1,0,0)‖ ≤ ε ∧ ‖T.z 0 (0,0,g,0)‖ ≤ ε ∧
      ∀ u, ‖T.z 0 (0,0,0,u) - u‖ ≤ ε*‖u‖ := by
  let δ := min (ε/18) (1/10)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨C,hC⟩ := (Tangent.Origin.window φ).exists
  filter_upwards [hC J,base_window φ β J,first_columns_at hd (min_le_right _ _) W φ m hm B J hu,
    matrix_covariance_column W φ m hm B J hu,first_mass_at he W φ m B J hu,
    mass_column_at he W φ m B J q.beta hu,noise_column_at he W φ m B J q.beta hu,
    matrix_column_at he W φ m B J q.beta hu,eventually_ge_atTop (4/ε)]
    with N hw₀ hx hcol hmat hm₀ hk₁ hk₂ hk₃ hN
  intro A θ w s hw p hp hg hq h j ha hE e T g
  have hh : (ν₀).real (h.safe j)ᶜ ≤ ε/4 := by
    refine hE.trans ?_
    rw [neg_mul, Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    have hb : 4/ε ≤ A := hN.trans p.low
    linarith only [(div_le_iff₀ he).mp hb, mul_le_mul_of_nonneg_right
      (show A ≤ Real.exp (100*A) by linarith only [s.pos,Real.add_one_le_exp (100*A)]) he.le]
  obtain ⟨hs,hb,hm'⟩ := hm₀ s hw p hp hq ha hh e
  obtain ⟨h₁,h₂⟩ := hcol hw p hp hx hw₀ hg hq ha hE e
  have hv := hmat hw p hp hx hw₀ hg hq ha hE e
  refine ⟨⟨hs,hb,hm',h₁,h₂.trans (mul_le_mul_of_nonneg_right ?_ hg.le),?_⟩,
    hk₁ s hw p hp hq ha e,hk₂ s hw p hp hq ha e,
    hk₃ s hw p hp hq ha (hh.trans (by linarith)) e⟩
  · linarith only [show δ ≤ ε/18 from min_le_left _ _]
  · intro H
    exact (hv H).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (sq_nonneg _) (by norm_num : (1:ℝ) ≤ 24)) (norm_nonneg _))

end Gauge
end Critical.Shield.Method.Vary
