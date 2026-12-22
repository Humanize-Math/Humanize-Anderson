import Critical.TransitArcLegTiltPoints
import Critical.TransitArcLegTiltGeometry

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegTiltLocalSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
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

theorem TailKernel.tilt_inside (h : TailKernel W hr Q w A N M ξ C α) (hw : 0 < w)
    (hm : 0 ≤ M) (ha : 0 ≤ A) (hf : TailWindow C α ξ κ N) (e : StripRates γ κ ρ)
    (hR : 2*legLimit ξ N*w ≤ R) (hp : dist p₀ x ≤ w) (q z : UnitTorus) :
    ∃ d : ℝ, Bound (Twin.law μ₀ (rawInfo W (Metric.closedBall x (R/4))).le) 4
        (fun v => physicalHeatSmoothedKernel hr (Q v.1 - Q v.2) (z,q)) d ∧
        edge γ w p₀ z*d ≤ (A/blockScale w)*(2*legLimit ξ N*localTail ρ w R) := by
  have hr₀ : 24*w ≤ R := (mul_le_mul_of_nonneg_right
    (by linarith only [hf.scale] : 24 ≤ 2*legLimit ξ N) hw.le).trans hR
  have hn := zero_lt_one.trans_le hf.large
  have hL : 1 ≤ legLimit ξ N := by linarith only [hf.scale]
  have hT : 0 ≤ localTail ρ w R := by unfold localTail; positivity
  have hB : 0 < blockScale w := by unfold blockScale; positivity
  by_cases hd : dist z x ≤ R/8 ∧ dist q z ≤ R/12
  · refine ⟨_,h.inside hf hR hd.1 hd.2 hw ha,?_⟩
    have hu := (e.close (p:=p₀) (z:=z) (by linarith only [hw,hr₀] : 0 ≤ R) hw).trans
      (le_mul_of_one_le_left hT hL)
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hu
      (show 0 ≤ 2*(A/blockScale w) by positivity)).trans_eq (by ring))
    ring
  refine ⟨_,h.pair hw hm ha hf z q _,?_⟩
  have hc : 2*N^(ξ/32) ≤ legLimit ξ N := (le_mul_of_one_le_right (by positivity)
    (Real.one_le_exp_iff.mpr (by linarith only [hf.rates.positive]))).trans hf.price
  have hu := mul_le_mul_of_nonneg_left (e.far hr₀ hw hp hd)
    (show 0 ≤ 2*N^(ξ/32) by positivity)
  have he := hu.trans (mul_le_mul_of_nonneg_right hc hT)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left he
    (show 0 ≤ 2*(A/blockScale w) by positivity)).trans_eq (by ring))
  ring

theorem TailKernel.tilt_point (h : TailKernel W hr Q w A N M ξ C α)
    (hw : 0 < w) (hm : 0 ≤ M) (ha : 0 ≤ A) (hf : TailWindow C α ξ κ N)
    (e : StripRates γ κ ρ) (hp : dist p₀ x ≤ w) (hq : dist q₀ y ≤ w) (z : UnitTorus) :
    ∃ d : ℝ, Bound μ₀ 4 (fun v => physicalHeatSmoothedKernel hr (Q v) (z,q₀)) d ∧
        edge γ w p₀ z*d ≤ (A/blockScale w)*(legLimit ξ N*edge (2*ρ) w x y) := by
  have hB : 0 < blockScale w := by unfold blockScale; positivity
  refine ⟨_,h.point hw hm ha hf z q₀,?_⟩
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (e.bound hf hw hp hq z) (by positivity)

end Critical.LinearFlow.Meter
