import Critical.TransitArcLegTiltLocal
import Critical.TransitArcLegTiltRule

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 350000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegTiltOutputSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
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

theorem TailKernel.strip (h : TailKernel W hr Q w A N M ξ C α) (hq : StronglyMeasurable Q)
    (hw : 0 < w) (hu : w ≤ 1) (hπ : 2*Real.pi*w ≤ 1) (ht : w^2 = t)
    (hm : 0 ≤ M) (ha : 0 ≤ A) (hf : TailWindow C α ξ κ N)
    (e : StripRates γ κ ρ) (hs : StripRule γ K) (h₁ : ‖a‖ ≤ 1/32)
    (hc : ‖c‖ ≤ D) (he : 2*legLimit ξ N ≤ E)
    (hb : D*(K*‖L‖/t*A)*(2*legLimit ξ N) ≤ B) (b : Seed.Cover w) :
    TwinTests W b hr (fun v => stripJet flatLeg t a L * (c • Q v)) B E ρ := by
  have hh : 0 < blockScale w := by unfold blockScale; positivity
  have hd := (norm_nonneg _).trans hc
  have hk := hs.pos
  have hn : 0 < legLimit ξ N := by linarith only [hf.scale]
  have ht' : 0 < t := ht ▸ sq_pos_of_pos hw
  constructor
  · intro i j p q hp hq'
    have h₀ : 0 < edge (2*ρ) w (b.center i) (b.center j) := Real.exp_pos _
    refine (hs.scaled (L:=L) hw hu hπ ht hr h₁ hc hq
      (show 0 ≤ A/blockScale w*(legLimit ξ N*edge (2*ρ) w (b.center i) (b.center j))
        by positivity) (h.tilt_point hw hm ha hf e hp hq')).mono ?_
    have h₁' : D*(K*‖L‖/t*A)*legLimit ξ N ≤ B :=
      (mul_le_mul_of_nonneg_left (by linarith only [hn] : legLimit ξ N ≤ 2*legLimit ξ N)
        (by positivity)).trans hb
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₁' h₀.le) hh.le)
    unfold Shield.Alarm.OffBall.Source.edge
    ring
  intro i j R hR _ p q hp _
  have hx : 2*legLimit ξ N*w ≤ R := (mul_le_mul_of_nonneg_right he hw.le).trans hR
  have h₀ : 0 < localTail ρ w R := by unfold localTail; positivity
  have hu' : StronglyMeasurable (fun v : (ℕ → Ω) × (ℕ → Ω) => Q v.1 - Q v.2) :=
    (hq.comp_measurable measurable_fst).sub (hq.comp_measurable measurable_snd)
  have hy := hs.scaled (L:=L) hw hu hπ ht hr h₁ hc hu'
    (show 0 ≤ A/blockScale w*(2*legLimit ξ N*localTail ρ w R) by positivity)
    (h.tilt_inside hw hm ha hf e hx hp q)
  simp only [smul_sub,mul_sub] at hy
  refine hy.mono ?_
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hb h₀.le) hh.le)
  ring

end Critical.LinearFlow.Meter
