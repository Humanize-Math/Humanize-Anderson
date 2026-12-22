import Critical.TransitArcLegOuterLocal

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegOuterAcrossSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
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

theorem OuterScale.contract (e : OuterScale γ β α K ξ C N) (hw : 0 < w)
    (x y : UnitTorus) {a : ℝ} (ha : 0 ≤ a) : edge γ w x y * a ≤ a := by
  have hg : 0 ≤ γ := by linarith only [e.positive,e.space]
  exact mul_le_of_le_one_left ha (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hg]) (by positivity)))

theorem SingleColumn.across (h : SingleColumn W hr Q w A N ξ C α)
    (e : OuterScale γ β α K ξ C N) (hw : 0 < w) (ha : 0 ≤ A) (p q : UnitTorus) :
    Across μ₀ hr Q p q w γ (A/blockScale w*N^(ξ/256)) := by
  have hn := zero_lt_one.trans_le e.large
  have hh : 0 ≤ A/blockScale w*N^(ξ/256) := by unfold blockScale; positivity
  intro z l
  exact ⟨_,h.size z l,(e.contract hw p z (mul_nonneg (Real.exp_pos _).le hh)).trans
    (e.contract hw q l hh)⟩

theorem SingleColumn.across_pair (h : SingleColumn W hr Q w A N ξ C α)
    (e : OuterScale γ β α K ξ C N) (hw : 0 < w) (ha : 0 ≤ A)
    (hd : ∀ p q : UnitTorus, ∀ z, ‖physicalHeatSmoothedKernel hr (Q z) (p,q)‖ ≤
      A/blockScale w*(N*edge β w p q))
    (hR : legLimit (ξ/2) N*w ≤ R) (hp : dist p₀ x ≤ w) (q : UnitTorus) :
    Across (Twin.law μ₀ (rawInfo W (Metric.closedBall x (R/4))).le) hr (twinGap Q) p₀ q w γ
      (2*(A/blockScale w*(N^C*Real.exp (-α*(R/w))+w^8)/N)) := by
  have hn := zero_lt_one.trans_le e.large
  have hb : 0 ≤ A/blockScale w := by unfold blockScale; positivity
  intro z l
  by_cases hu : dist z x ≤ R/8 ∧ dist l z ≤ R/12
  · have hh : 0 ≤ 2*(A/blockScale w*(N^C*Real.exp (-α*(R/w))+w^8)/N) := by positivity
    exact ⟨_,h.inside e hw.le hR hu.1 hu.2,
      (e.contract hw p₀ z (mul_nonneg (Real.exp_pos _).le hh)).trans (e.contract hw q l hh)⟩
  refine ⟨_,h.distant hw ha e.large hd z l _,?_⟩
  exact (mul_le_mul_of_nonneg_left (e.contract hw q l
    (by unfold Source.edge; positivity)) (Real.exp_pos _).le).trans (e.far_cost hw hR hp hu hb)

end Critical.LinearFlow.Meter
