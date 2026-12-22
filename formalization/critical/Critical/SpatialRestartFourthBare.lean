import Critical.SpatialRestartFourthShift

noncomputable section
namespace Critical.Shield.Spatial.Quartic
open PAM4D FixedMass MeasureTheory Modes Filter ProbabilityTheory
open Topology Set
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap ComplexConjugate
local instance quarticBareFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000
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


def bare (o : Optic Z β) (hG : matrixCube G (1/8)) (v : UV) (t : ℝ) (i : ℕ) :=
  envelope (slope o t i) 0 (readHeat hG v t i)

theorem bare_nn (o : Optic Z β) (hG : matrixCube G (1/8)) (v : UV) (t : ℝ) (i : ℕ) (x : UnitTorus) :
    0 ≤ bare o hG v t i x :=
  env_nn (slope_pos _ _ _).le le_rfl (finite_read _ _ _ _) _

theorem bare_heat (o : Optic (Space Ω) β) (h : Channel a W₀ j (Real.exp t) M hG)
    (u : UV) (i : ℕ) (x : UnitTorus) :
    W x (width t i) o.ξ (heat a.a (width t i ^2/2) u) ≤
      o.F*width t i^2*bare o hG u t i x := by
  have hr := h.small.shrink (width_pos t i) (width_le t i)
  apply o.windowI hr (slope_small o t i) (bare_nn _ _ _ _ _ _) x
  rw [h.symbol,width_sq,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  filter_upwards [value_ae hG (stage_pos t i) u] with y hy
  rw [←hy]
  have hw := env_ge (b:=0) (slope_pos o t i).le (finite_read hG u t i) x y
  rw [add_zero] at hw
  exact hw

theorem bare_solve (o : Optic (Space Ω) β) (h : Channel a W₀ j (Real.exp t) M hG)
    (v : UnitTorusDomain) (hi : 1 ≤ i) (hs : a.τ ≤ stage t i) (x : UnitTorus) (ξ : ℝ) :
    W x (width t i) o.ξ v / (width t i)^2 ≤ gain o ξ * bare o hG v t i x +
      2/β * W x (width t i) o.ξ (behind a j (width t i) z v) := by
  have hr := h.small.shrink (width_pos t i) (width_le t i)
  have he : a.τ ≤ width t i ^ 2 := by rw [width_sq]; linarith only [hs,stage_pos t i]
  have hh := behind_solve (z:=z) o h hr he (upper_width t hi) v x
  have hβ := q.beta
  have hc := o.hc
  have hp := hr.pos
  have hw := mul_le_mul_of_nonneg_left (bare_heat o h v i x)
    (by positivity : 0 ≤ 6*o.C/β)
  have hg : 6*o.C/β*o.F ≤ gain o ξ := by
    refine le_trans (le_add_of_nonneg_right ?_) (le_add_of_nonneg_right (convert_nn ξ o.ξ))
    exact mul_nonneg (by positivity) o.hF
  rw [div_le_iff₀ (by positivity)]
  have hn := mul_le_mul_of_nonneg_right hg
    (mul_nonneg (bare_nn o hG v t i x) (sq_nonneg (width t i)))
  linarith only [hh,hw,hn]

end Critical.Shield.Spatial.Quartic
