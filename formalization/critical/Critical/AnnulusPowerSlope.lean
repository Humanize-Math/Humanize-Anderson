import Critical.AnnulusPowerTouch

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance highSlopeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
set_option synthInstance.maxHeartbeats 80000
local notation "UV" => UnitTorusL2
local notation "Field" => C(UnitTorus,ℂ)
local notation "ν" => (volume : Measure UnitTorus)
local notation "Law" => ProbabilityMeasure UnitTorus
variable {μ ρ : Law} {f g : Field} {s t ε : ℝ} {i j k n : ℕ}


open RealAxis RealAxis.HeatSymbol Alarm.Mass Trajectory.FirstContact Decay
variable {G : KineticMatrix} {Z : Type} [MeasurableSpace Z] {β a κ C D B : ℝ} {x y : UnitTorus}
open Alarm Readout Pulse Screen.CutHeat Reset Method.MeanPath Seed
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {L A N M ξ T τ w : ℝ} {q : Plan β} {m : Method q.setup}
  {r d η K ρ : ℝ} {a : Course (Space Ω) m}
  {z : Space Ω} {l : ℕ} {u : UV}
  {o : Optic (Space Ω) β} {hG : matrixCube G (1/8)}




theorem power16_linear {x y c : ℝ} (hc : 0 ≤ c) (hy : 0 ≤ y)
    (h : x^16 ≤ c * y^16) : x ≤ (1+c)*y := by
  refine le_of_pow_le_pow_left₀ (by decide : (16:ℕ) ≠ 0) (by positivity) ?_
  rw [mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)).trans
    (le_self_pow₀ (by linarith : 1 ≤ 1+c) (by decide : (16:ℕ) ≠ 0))) (by positivity))

def light16 (o : Optic Z β) := 1 + volumeFee o.ξ o.hi^8
theorem light16_large (o : Optic Z β) : 1 ≤ light16 o :=
  le_add_of_nonneg_right (by positivity)

theorem local16 (o : Optic Z β) (hG : matrixCube G (1/8)) (v : UnitTorusDomain)
    (hs : Small (width t i)) :
    cost16 (width t i) o.ξ v ≤ (width t i)^2 *
      (light16 o * surface16 (reads hG v t i) + cost16 (width t i) o.ξ ((matrixHeat G hG).D v)) := by
  let s := width t i
  let α := matrixHeat G hG
  let V := α.D v
  let f := reads hG v t i
  have ht := stage_pos t i
  have hp := hs.pos
  have hx : stage t i ≤ s^2 := by rw [show s^2 = 2*stage t i from width_sq t i]; linarith
  have hc : cost16 s o.ξ (heat α (stage t i) v) ≤ s^2 * (light16 o * surface16 f) := by
    have he : l2 f = heat α (stage t i) v := Lp.ext ((l2_ae _).trans (value_ae hG ht v))
    rw [← he,mul_comm (s^2),← div_le_iff₀ (sq_pos_of_pos hp)]
    exact power16_linear (by positivity : 0 ≤ volumeFee o.ξ o.hi ^8) (surface16_nn _)
      (by rw [surface16_pow];exact free_cost16 hs o.hi f)
  have he : cost16 s o.ξ (green α (stage t i) V) ≤ s^2 * cost16 s o.ξ V := by
    unfold cost16
    rw [←sixteen_scale (W_cts _ _ _) (sq_nonneg _)]
    refine sixteen_mono (continuous_const.mul (W_cts _ _ _)) (fun _ => W_nn _ _ _ _) ?_
    intro x
    rw [show s^2 = 2*stage t i from width_sq t i]
    exact (o.smooth hs o.hi (le_max_right _ _)).free hG ht hx x V
  have h := cost16_add s o.ξ (heat α (stage t i) v) (green α (stage t i) V)
  change cost16 s o.ξ v ≤ s^2 * (light16 o * surface16 f + cost16 s o.ξ V)
  rw [mul_add]
  simpa only [V,← Fourth.fundamental α ht v] using h.trans (add_le_add hc he)

end Critical.Shield.Spatial.Quartic
