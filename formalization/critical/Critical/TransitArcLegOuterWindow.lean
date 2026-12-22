import Critical.TransitArcLegOuterConvert

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegOuterWindowSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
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


variable {β δ ρ : ℝ} {a' a₀' : Coordinates.Kinetic}


variable {u : Coordinates.Kinetic} {hr' : 0 < t/512} {β₀ : ℝ}


def OuterWindow (δ B C α ξ N : ℝ) : Prop :=
  ∃ D β γ K β₀, OuterBase δ B D β ∧ OuterRule D β γ K ∧
    ReferenceWindow δ B β₀ N ∧ OuterScale γ β₀ α K ξ C N

theorem outer_windows (hd : 0 < δ) (hb : 0 ≤ B) (hx : 0 < ξ) :
    ∃ α₀ > (0:ℝ), ∀ α, 0 < α → α ≤ α₀ → ∀ C, 2 ≤ C →
      ∀ᶠ N in atTop, OuterWindow δ B C α ξ N := by
  obtain ⟨D,β,h⟩ := outer_base hd hb
  obtain ⟨γ,K,g⟩ := outer_rule h.pos h.decay
  obtain ⟨β₀,hβ₀,hf⟩ := reference_windows hd hb
  obtain ⟨α₀,hα₀,he⟩ := outer_scales g.positive hβ₀ hx K
  refine ⟨α₀,hα₀,?_⟩
  intro α hα h₀ C hc
  filter_upwards [hf,he α hα h₀ C hc] with N hf' he'
  exact ⟨D,β,γ,K,β₀,h,g,hf',he'⟩

omit [StandardBorelSpace Ω] in
theorem Secure.switch_self (h : Secure d t u M) :
    switchedColumn d h.positive h.small h.small = centeredColumn d t u h.small := by
  funext z
  rw [h.switch_column h,sub_self,mul_zero,zero_mul,add_zero,one_mul,mul_one]

open Modes

theorem OuterWindow.column (e : OuterWindow δ B C α ξ N)
    (hw : 0 < w) (hu : w ≤ 1) (hπ : 2*Real.pi*w ≤ 1) (ht : w^2 = t)
    {G₀ : KineticMatrix} (hG : matrixCube G₀ (1/8))
    (hD : d.ref.D = (matrixKinetic G₀ hG).D) (hV : ∀ z, Decay.Prepared (d.V z) w B)
    (h : Secure d t u (t/δ)) (g : Secure d t a (t/δ)) (hn : ‖u‖ ≤ 1/32)
    (hs : ∀ {b : Coordinates.Kinetic}, Secure d t b (t/δ) →
      StronglyMeasurable (reaction d t b))
    (hh : StronglyMeasurable (switchedColumn d h.positive h.small h.small))
    (h₀ : SingleColumn W hr' (centeredColumn d t u h.small) w (t*(Real.sqrt N)⁻¹) N ξ C α) :
    NearKernel W hr' (switchedColumn d h.positive h.small g.small)
      w (t*(Real.sqrt N)⁻¹) N (ξ/2) C α := by
  obtain ⟨D,β,γ,K,β₀,hb,hrule,hf,he⟩ := e
  have hh' : OuterUse d t w δ B D β γ K :=
    ⟨hb,hrule,hw,hu,hπ,ht,fun {_} g z hr =>
      hb.sample hw hu hπ ht hG z hr hD (fun {_ _} hf => hV z hf) g,hs⟩
  rw [← h.switch_self] at h₀
  have hp := h.positive
  exact hh'.convert h g h.small hn hh he (by positivity) h₀
    (fun p q z => hf hw hu hπ ht hG z hr' h.small hn hD (fun {_ _} hf => hV z hf) h p q)

end Critical.LinearFlow.Meter
