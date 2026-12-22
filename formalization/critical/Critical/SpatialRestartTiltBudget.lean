import Critical.SpatialRestartTiltSmooth

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 550000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω} {Y : ℕ → ℝ → Channels Ω}
variable {K N σ d e r s u : ℝ} {x L : Coordinates.Kinetic}
open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)
open LinearFlow.Meter (metricSymbol)
open Warm (leg shade shade_pos)
local notation "I" => Grid 4
local notation "H" => Origin.root N
variable {k i j l : I}

namespace Tilt
open Warm
open TwoLoop.Return.Difference.Fourth (character)
local notation "χ" => compactTorusCharacter 1
local notation "ν" => Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus)
local notation "π₄" => Measure.prod (ν) (ν)
variable {m w : I} {A C : ℝ} {U : Tap → Slot Ω}
open scoped ENNReal NNReal
set_option synthInstance.maxSize 1024

/-- Simultaneous spatial moment bounds for the ports, the trilinear source
and the varying diagonal coefficient. -/
structure Smooth (μ : Measure Ω) (V : Channels Ω) (s N σ : ℝ) : Prop where
  second : Second μ V s (1/(Origin.root N)^99) (σ*(1/(Origin.root N)^39))
  third : Third μ V s (1/(Origin.root N)^149) (σ*(1/(Origin.root N)^89))
  mean : ∀ k : I, s * frequency k ≤ 1 →
    s*‖Feed.B μ V k - Feed.B μ V 0‖ ≤ 2*((Origin.root N)^15*σ)*(s*frequency k)

theorem second_mono {P Q P' Q' : ℝ} (h : Second μ V s P Q) (hs : 0 ≤ s)
    (hp : P ≤ P') (hq : Q ≤ Q') : Second μ V s P' Q' := by
  intro k i j l m hk b
  have he := h k i j l m hk
  have hh : 0 ≤ 146*(s*frequency k) := mul_nonneg (by norm_num)
    (mul_nonneg hs (squareSum_nonneg _))
  exact ⟨he.1.trans (mul_le_mul_of_nonneg_left hp hh),he.2.trans (mul_le_mul_of_nonneg_left hq hh)⟩

theorem third_mono {P Q P' Q' : ℝ} (h : Third μ V s P Q) (hs : 0 ≤ s)
    (hp : P ≤ P') (hq : Q ≤ Q') : Third μ V s P' Q' := by
  intro k i j l m hk w b
  have he := h k i j l m hk w
  have hh : 0 ≤ 146*(s*frequency k) := mul_nonneg (by norm_num)
    (mul_nonneg hs (squareSum_nonneg _))
  exact ⟨he.1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp hs) hh),
    he.2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq hs) hh)⟩

theorem costs (hn : Wide N) (hs : 0 ≤ σ) (ha : A ≤ H) :
    A*(1/Real.sqrt N)^2 ≤ 1/(H)^99 ∧ A*(1/Real.sqrt N)*duoScale N σ ≤ σ*(1/(H)^39) ∧
    A*(1/Real.sqrt N)^3 ≤ 1/(H)^149 ∧ A*(1/Real.sqrt N)^2*duoScale N σ ≤ σ*(1/(H)^89) := by
  have hp := zero_lt_one.trans_le hn.1
  have hh : 0 < H := by linarith only [hn.2.1]
  have hw : 1/Real.sqrt N = 1/(H)^50 := by
    unfold Origin.root
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hp.le]
    norm_num
  rw [hw,duoScale]
  have h₀ : 0 ≤ 1/(H)^50 := by positivity
  have h₁ : 0 ≤ (H)^10*σ := by positivity
  refine ⟨(mul_le_mul_of_nonneg_right ha (sq_nonneg _)).trans_eq ?_,
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha h₀) h₁).trans_eq ?_,
    (mul_le_mul_of_nonneg_right ha (pow_nonneg h₀ 3)).trans_eq ?_,
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (sq_nonneg _)) h₁).trans_eq ?_⟩
  all_goals field_simp; ring

theorem thermal {Q : ℝ} (hr : RealModes (Feed.B μ V))
    (hf : ThermalVariation (paired μ V) s s Q) (hc : 8*Q ≤ (H)^15*σ)
    (hs : 0 < s) (hk : s * frequency k ≤ 1) :
    s*‖Feed.B μ V k - Feed.B μ V 0‖ ≤ 2*((H)^15*σ)*(s*frequency k) := by
  have hp := thermal_test hr hf hs hk
  have hm := LinearFlow.Meter.symbol_cost (Match.project (paired μ V)) k
  have hb : 0 ≤ frequency k := squareSum_nonneg _
  have hx := hf.positive
  let q := metricSymbol (Match.project (paired μ V)) k
  let c := Feed.B μ V k - Feed.B μ V 0
  have he : ‖c‖ ≤ ‖c+(q:ℂ)‖ + |q| := by
    simpa only [add_neg_cancel_right,norm_neg,Complex.norm_real,Real.norm_eq_abs]
      using norm_add_le (c+(q:ℂ)) (-(q:ℂ))
  refine (mul_le_mul_of_nonneg_left he hs.le).trans ?_
  rw [mul_add]
  have hw : |q| ≤ 4*Q*frequency k := by
    linarith only [hm,mul_le_mul_of_nonneg_right hf.matrix hb]
  have ht := mul_nonneg hs.le hb
  have hv := mul_le_mul_of_nonneg_left (show (s*frequency k)^2 ≤ s*frequency k from by rw [pow_two];exact mul_le_of_le_one_left ht hk)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) hx)
  change s*‖c+(q:ℂ)‖ ≤ _ at hp
  linarith only [hp,hv,mul_le_mul_of_nonneg_left hw hs.le,
    mul_le_mul_of_nonneg_right hc ht,mul_nonneg hx ht]

end Tilt
end Critical.Tangent.Cubic.Feed.Scalar

