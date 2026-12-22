import Critical.TransitArcMeanMask
import Critical.TransitArcScalarFade
import Critical.FastOrbit

import Critical.TransitArcMeanSignal
import Critical.TangentFlowSourceMean

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 350000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcScalarPriceSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm Shield.Alarm.Mass Shield.Alarm.OffBall Seed ProbabilityTheory
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {F G : (ℕ → Ω) → E₀} {t w A B K D κ R : ℝ} {b : Seed.Cover w}
local notation "ν₀" => Seed.product P

open Tangent.Even Trajectory.FirstContact.Outer.Modulation
local notation "μ₀" => (Seed.product P : Measure (ℕ → Ω))
variable {f : Fin b.n → (ℕ → Ω) → E₀}

open RealAxis
variable {a₀ : HeatSymbol} {a L : Coordinates.Kinetic} {s η σ N Z : ℝ}
  {p : Seed.Cover (Real.sqrt t)} {d : Modes.Sample (ℕ → Ω)} {Q : (ℕ → Ω) → Op}



open TwoLoop.Return.Difference Trajectory.Body
variable {ξ : ℝ}

variable {x : Coordinates.Kinetic} {M : ℝ}


local notation "mode" => torusOperatorMode 1
variable {U : (ℕ → Ω) → Op} {i j : Fin 4}


variable {H : ℝ} {S : Set (ℕ → Ω)} {k : Grid 4}


theorem Secure.height_price (h : Secure d t x M) (hu : t ≤ 1) (hm : M ≤ H)
    (hh : 256 ≤ H) (hw : 1/t ≤ H) (z : ℕ → Ω) :
    |ordinary d t x 0 z| ≤ H^6 := by
  have ht := h.positive
  have hp := refSum_pos ht h.small 0
  have ha : 1 ≤ H := by linarith only [hh]
  have hb := zero_lt_one.trans_le ha
  have hc : t*refSum t x 0 ≤ 256 :=
    (shape_zero ht hu h.small).2.trans (by norm_num)
  have he : refSum t x 0 ≤ H^2 := by
    have hg := (le_div_iff₀' ht).mpr hc
    rw [← mul_one_div] at hg
    exact hg.trans ((mul_le_mul hh hw (by positivity) hb.le).trans_eq (sq H).symm)
  have hy : |entry (mode 0) (reaction d t x z)| ≤ H :=
    (entry_le _ ((torusOperatorMode_orthonormal 1).norm_eq_one _) _).trans ((h.solve z).2.trans hm)
  rw [ordinary,diagonal]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_pos hp]
  refine (add_le_add (mul_le_mul (pow_le_pow_left₀ hp.le he 2) hy
    (abs_nonneg _) (sq_nonneg _)) he).trans ?_
  linarith only [pow_le_pow_right₀ ha (show 2 ≤ 5 by decide),
    mul_le_mul_of_nonneg_left (show 2 ≤ H by linarith only [hh]) (show 0 ≤ H^5 by positivity)]

theorem scalar_mixed {δ : ℝ} (hd : δ < 1/200)
    (hf : Secure d t x M) (hu : t ≤ 1) (hm : M ≤ H)
    (hn : 1 ≤ N) (hn' : N ≤ H) (hh : 256 ≤ H) (hw : 1/t ≤ H)
    (hσ : 0 ≤ σ) (hS : MeasurableSet S) (ha : (μ₀).real Sᶜ*H^32 ≤ 1)
    (hi : Integrable Q μ₀) (hQ : ∀ᵐ z ∂μ₀, ‖Q z‖ ≤ σ*H^14) :
    |N*Moment.drift μ₀ (ordinary d t x 0) (signal t x Q 0) -
      N*(2*cov μ₀ (ordinary d t x 0) (S.indicator (signal t x Q 0)))| ≤
        N^(-(2*δ))*σ/4 := by
  have hp := zero_lt_one.trans_le hn
  have hx : ∀ᵐ z ∂μ₀, |signal t x Q 0 z| ≤ σ*H^18 := by
    filter_upwards [hQ] with z hz
    exact signal_point (i:=0) (j:=0) hf.positive hu hf.small hh hw (Or.inl rfl) z hz
  have he := drift_fade ((hf.ordinary_mem 0).integrable (by norm_num))
    (signal_integrable hi t x 0) hS (by positivity) (hf.height_price hu hm hh hw) hx
  rw [← mul_sub,abs_mul,abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left he hp.le).trans
    (drift_fade_fee hd hn hn' hh hσ measureReal_nonneg ha)

end Critical.LinearFlow.Meter
