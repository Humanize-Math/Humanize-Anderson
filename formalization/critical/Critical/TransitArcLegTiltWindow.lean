import Critical.TransitArcLegTiltLocal
import Critical.TransitArcLegTiltRule

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegTiltWindowSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield Shield.Alarm Shield.Alarm.Mass Shield.Alarm.OffBall Seed ProbabilityTheory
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

variable {i j : Fin b.n} {r : ℝ} {hr : 0 < r}

local notation "μ₂" => (Measure.prod μ₀ μ₀)

open Shield.Method
open scoped ScoreNoise
variable {S : Set UnitTorus}
local notation "vol₀" => (volume : Measure UnitTorus)

variable {T : localNoise univ → Op}

open Tangent.Even.Pieces

variable [StandardBorelSpace Ω] {x y : UnitTorus}

variable {C α ξ M : ℝ}


open Shield.Alarm.OffBall.Source
variable {γ : ℝ} {p₀ q₀ : UnitTorus}


variable {ρ : ℝ}


variable {E : ℝ} {c : ℂ}


def StripWindow (C α ξ ρ N : ℝ) : Prop :=
  ∃ γ κ K : ℝ, StripRule γ K ∧ StripRates γ κ ρ ∧ TailWindow C α (ξ/2) κ N ∧
    2*legLimit (ξ/2) N ≤ legLimit ξ N ∧ 4*K*legLimit (ξ/2) N ≤ legLimit ξ N

theorem strip_windows (hc : 0 ≤ C) (ha : 0 < α) (hx : 0 < ξ) :
    ∃ ρ > (0:ℝ), ∀ᶠ N in atTop, StripWindow C α ξ ρ N := by
  obtain ⟨κ,hk⟩ := tail_rates hc ha (half_pos hx)
  obtain ⟨γ,K,hs⟩ := strip_rules
  obtain ⟨ρ,he⟩ := strip_rates hs.positive hk.positive
  refine ⟨ρ,he.positive,?_⟩
  have hu : Tendsto (legLimit (ξ/2)) atTop atTop :=
    tendsto_rpow_atTop (show 0 < ξ/2/16 by positivity)
  filter_upwards [hk.window,hu.eventually (eventually_ge_atTop (4*K))]
    with N hw hn
  have hp := zero_lt_one.trans_le hw.large
  have hh : legLimit ξ N = legLimit (ξ/2) N * legLimit (ξ/2) N := by
    unfold legLimit
    rw [← Real.rpow_add hp]
    congr 1
    ring
  have h₀ : 0 ≤ legLimit (ξ/2) N := by linarith only [hw.scale]
  refine ⟨γ,κ,K,hs,he,hw,?_,?_⟩
  · rw [hh]
    exact mul_le_mul_of_nonneg_right (by linarith only [hw.scale]) h₀
  rw [hh]
  exact mul_le_mul_of_nonneg_right hn h₀

theorem TwinTests.weaken (h : TwinTests W b hr Q A D κ) (hw : 0 < w)
    (ha : 0 ≤ A) (hab : A ≤ B) (hd : 0 ≤ D) (he : D ≤ E) (hk : ρ ≤ κ) :
    TwinTests W b hr Q B E ρ := by
  have hh : 0 < blockScale w := by unfold blockScale; positivity
  constructor
  · intro i j p q hp hq
    refine (h.size i j p q hp hq).mono (div_le_div_of_nonneg_right ?_ hh.le)
    unfold rowPrice
    exact mul_le_mul hab (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (by linarith only [hk]) (by positivity)))
      (Real.exp_pos _).le (ha.trans hab)
  intro i j R hR hx p q hp hq
  have hu := (mul_le_mul_of_nonneg_right he hw.le).trans hR
  have hr' := (mul_nonneg hd hw.le).trans hu
  refine (h.near i j R hu hx p q hp hq).mono (div_le_div_of_nonneg_right ?_ hh.le)
  unfold localTail
  exact mul_le_mul hab (add_le_add (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hk) (by positivity))) le_rfl)
    (by positivity) (ha.trans hab)

theorem StripWindow.plain (h : StripWindow C α ξ ρ N) (hw : 0 < w) (hm : 0 ≤ M) (ha : 0 ≤ A)
    (d : TailKernel W hr Q w A N M (ξ/2) C α) (b : Seed.Cover w) :
    TwinTests W b hr Q (legLimit ξ N*A) (legLimit ξ N) ρ := by
  obtain ⟨_,κ,_,_,he,hf,hs,_⟩ := h
  have hn : 0 ≤ legLimit (ξ/2) N := by linarith only [hf.scale]
  have hl : legLimit (ξ/2) N ≤ legLimit ξ N := by linarith only [hn,hs]
  exact (d.twins b hw hm ha hf).weaken hw (mul_nonneg hn ha)
    (mul_le_mul_of_nonneg_right hl ha) hn hl (by linarith only [he.window,he.positive])

end Critical.LinearFlow.Meter
