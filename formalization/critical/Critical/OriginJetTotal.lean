import Critical.OriginJetLength
import Critical.OriginJetScalar
import Critical.OriginNoiseReal

/-! Absorb the scalar and variance-direction corrections into the
budget left by the two-mode cancellation. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originWaveTotalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




theorem absorb_jet_error {x ℓ K α : ℝ} (hc : 0 ≤ C) (hC : 2*C+2 ≤ x) (hα : 2*(K+6) ≤ α)
    (hs : Small x g ℓ) (hg : 1 ≤ 2*g*x^50) (ha : |a| ≤ 2*C*(g*ℓ^2)^2)
    (hb : |b| ≤ (2+C)*(g^2)^2) :
    x^(-104:ℤ)+K*g^2*(x^2)⁻¹ + |a| * x^(-20:ℤ) + |b/g| * (1/50) ≤
      α*g*(g*(x^2)⁻¹)/2 := by
  have hx := zero_lt_one.trans_le hs.unit
  have h₀ := hs.positive
  have hl := zero_lt_one.trans_le hs.lower
  have h₁ : x^(-104:ℤ) ≤ 4*g^2*(x^2)⁻¹ := by
    have hh := one_le_pow₀ (n:=2) hg
    rw [show (-104:ℤ) = -((104:ℕ):ℤ) by rfl,zpow_neg,zpow_natCast]
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ x^4 by positivity),
      pow_le_pow_right₀ hs.unit (by decide : 2 ≤ 4)]
  have h₂ : |a| * x^(-20:ℤ) ≤ g^2*(x^2)⁻¹ := by
    have ht : |a| ≤ x*(g*(x^2)^2)^2 := by
      refine ha.trans ?_
      gcongr
      · linarith only [hC]
      · exact hs.upper
    refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans ?_
    rw [show (-20:ℤ) = -((20:ℕ):ℤ) by rfl,zpow_neg,zpow_natCast]
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs.unit
      (by decide : 11 ≤ 20)) (sq_nonneg g)]
  have h₃ : |b/g| * (1/50) ≤ g^2*(x^2)⁻¹ := by
    rw [abs_div,abs_of_pos h₀]
    refine (mul_le_of_le_one_right (by positivity) (by norm_num : (1:ℝ)/50 ≤ 1)).trans ?_
    apply (div_le_div_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_right
      (by linarith only [hc,hC] : 2+C ≤ x) (sq_nonneg _))) h₀.le).trans
    field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs.unit
      (by decide : 3 ≤ 30)) h₀.le).trans hs.rate) (show 0 ≤ g^3 by positivity)]
  have h₄ := mul_le_mul_of_nonneg_right hα (show 0 ≤ g^2*(x^2)⁻¹ by positivity)
  linarith only [h₁,h₂,h₃,h₄]

theorem vector_total {X : Velocity MatrixData →ₗ[ℝ] MatrixData}
    {M K α : ℝ} {Y : MatrixData} (hg : 0 < g)
    (hl : ‖X (1,0,0,0)-Y‖ ≤ M) (hy : ‖Y‖ ≤ K)
    (hm : ‖X (0,1,0,0)‖ ≤ α) (hn : ‖X (0,0,g,0)‖ ≤ 1/50) :
    ‖X (1,a,b,0)‖ ≤ M + K + |a| * α + |b/g| * (1/50) := by
  have he : (1,a,b,0) = (1,0,0,0) + a • (0,1,0,0) + (b/g) • ((0,0,g,0) : Velocity MatrixData) := by
    simp [Prod.smul_mk,hg.ne']
  have hh : ‖X (1,0,0,0)‖ ≤ M+K :=
    by linarith only [norm_sub_norm_le (X (1,0,0,0)) Y,hl,hy]
  rw [he,map_add,map_add,map_smul,map_smul]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hh ?_)) ?_)
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hn (abs_nonneg _)

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

def FirstLength (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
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
        N^(1/2000:ℝ)*g*(g*N^(-1/50:ℝ))/2

theorem first_length (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) (hc : 0 ≤ C)
    (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, FirstLength W φ m B J C N hu := by
  obtain ⟨K,-,hK⟩ := kinetic_modes φ hc
  filter_upwards [length_remainder W φ m B J hu,scalar_small W φ m B J hu,
    noise_column W φ m B J q.beta hu,hK,grows.eventually (eventually_ge_atTop (16:ℝ)),
    grows.eventually (eventually_ge_atTop (Real.exp 1)),
    grows.eventually (eventually_ge_atTop (2*C+2)),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2000)).eventually
      (eventually_ge_atTop (2*(K+6)))] with N h₁ h₂ h₃ h₄ hx he hC hα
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
