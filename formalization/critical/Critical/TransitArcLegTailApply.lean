import Critical.TransitArcLegTailPlain
import Critical.TransitArcLegTailCap

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegTailApplySeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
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



open Modes
variable {δ : ℝ}

def ReferenceWindow (δ B α N : ℝ) : Prop :=
  ∀ {w t : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 → w^2 = t →
    ∀ {Ω : Type} [MeasurableSpace Ω] {G₀ : KineticMatrix}
    (hG : matrixCube G₀ (1/8)) {d : Modes.Sample (ℕ → Ω)} {a x : Coordinates.Kinetic}
    (z : ℕ → Ω) (hr : 0 < t/512) (hx : ‖x‖ ≤ 1/8),
    ‖x‖ ≤ 1/32 → d.ref.D = (matrixKinetic G₀ hG).D → Decay.Prepared (d.V z) w B →
    ∀ hs : Secure d t a (t/δ), ∀ p q : UnitTorus,
    ‖physicalHeatSmoothedKernel hr (switchedColumn d hs.positive hx hs.small z) (p,q)‖ ≤
      t*(Real.sqrt N)⁻¹/blockScale w*(N*Real.exp (-α*(dist p q/w)))

theorem reference_windows (hd : 0 < δ) (hb : 0 ≤ B) :
    ∃ α, 0 < α ∧ ∀ᶠ N in atTop, ReferenceWindow δ B α N := by
  obtain ⟨C,α,hc,hα,h⟩ := switched_cap hd hb
  refine ⟨α,hα,?_⟩
  filter_upwards [eventually_ge_atTop ((4096*C)^2),
    eventually_ge_atTop (1:ℝ)] with N hu' hn
  have hu : 4096*C ≤ Real.sqrt N := (Real.le_sqrt (by positivity) (zero_le_one.trans hn)).mpr hu'
  intro w t hw h₀ hπ ht Ω _ G₀ hG d a x z hr hx hs hD hV h₁ p q
  exact (h hw h₀ hπ ht hG z hr hx hs hD (fun {_ _} hf => hV hf) h₁ p q).trans
    ((mul_le_mul_of_nonneg_right (tail_amplitude hw ht hn hu) (Real.exp_pos _).le).trans_eq
      (mul_assoc _ _ _))

theorem ReferenceWindow.plain (h : ReferenceWindow δ B α N) (hk : κ ≤ α)
    (hw : 0 < w) (hu : w ≤ 1) (hπ : 2*Real.pi*w ≤ 1) (ht : w^2 = t)
    {G₀ : KineticMatrix} (hG : matrixCube G₀ (1/8))
    {x : Coordinates.Kinetic} (hx : ‖x‖ ≤ 1/8) (hs : ‖x‖ ≤ 1/32)
    (hD : d.ref.D = (matrixKinetic G₀ hG).D) (hV : ∀ z, Decay.Prepared (d.V z) w B)
    (h₁ : Secure d t a (t/δ)) (hr : 0 < t/512)
    (hc : 1 ≤ C) (hm : N ≤ M) (hn : 1 ≤ N)
    (e : NearKernel W hr (switchedColumn d h₁.positive hx h₁.small)
      w (t*(Real.sqrt N)⁻¹) N ξ C κ) :
    TailKernel W hr (switchedColumn d h₁.positive hx h₁.small)
      w (t*(Real.sqrt N)⁻¹) N M ξ C κ := by
  have ht' := h₁.positive
  have hp := zero_lt_one.trans_le hn
  have hh : 0 < blockScale w := by unfold blockScale; positivity
  apply e.with_decay hw (by positivity) hn hc hm
  intro p q z
  refine (h hw hu hπ ht hG z hr hx hs hD (fun {_ _} hf => hV z hf) h₁ p q).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hk) (by positivity))) hp.le) (by positivity)

end Critical.LinearFlow.Meter
