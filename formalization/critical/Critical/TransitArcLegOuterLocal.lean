import Critical.TransitArcLegOuterGeometry

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegOuterLocalSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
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

structure SingleColumn (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hr : 0 < r) (Q : (ℕ → Ω) → Op) (w A N ξ C α : ℝ) : Prop where
  size : ∀ p q : UnitTorus, EntryPrice μ₀ hr Q p q (A/blockScale w*N^(ξ/256))
  localize : ∀ p : UnitTorus, ∀ R : ℝ, legLimit (ξ/4) N*w ≤ R →
    ∀ q : UnitTorus, dist q p ≤ R/6 →
      EntryPrice (Twin.law μ₀ (rawInfo W (Metric.closedBall p (R/4))).le) hr (twinGap Q) p q
        (A/blockScale w*(N^C*Real.exp (-(2*α)*(R/w))+w^8)/N)

theorem SingleColumn.inside (h : SingleColumn W hr Q w A N ξ C α)
    (e : OuterScale γ β α K ξ C N) (hw : 0 ≤ w) (hR : legLimit (ξ/2) N*w ≤ R)
    (hp : dist p₀ x ≤ R/8) (hq : dist q₀ p₀ ≤ R/12) :
    EntryPrice (Twin.law μ₀ (rawInfo W (Metric.closedBall x (R/4))).le) hr
      (twinGap Q) p₀ q₀ (2*(A/blockScale w*(N^C*Real.exp (-α*(R/w))+w^8)/N)) := by
  have he : legLimit (ξ/4) N*w ≤ R/2 := by
    linarith only [hR,mul_le_mul_of_nonneg_right e.smaller hw]
  have hu := h.localize p₀ (R/2) he q₀ (by linarith only [hq])
  have hs : Metric.closedBall p₀ (R/2/4) ⊆ Metric.closedBall x (R/4) := by
    intro z hz
    rw [Metric.mem_closedBall] at hz ⊢
    linarith only [hz,hp,dist_triangle z p₀ x]
  rw [show -(2*α)*(R/2/w) = -α*(R/w) by ring] at hu
  have hi := Bound.integral (h.size p₀ q₀) (by decide)
  simp only [EntryPrice,twinGap,physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,
    inner_sub_right] at hu hi ⊢
  exact Twin.enlarge (rawInfo_mono hs) (rawInfo W _).le hu (by decide) hi

theorem SingleColumn.distant (h : SingleColumn W hr Q w A N ξ C α)
    (hw : 0 < w) (ha : 0 ≤ A) (hn : 1 ≤ N)
    (hd : ∀ p q : UnitTorus, ∀ z, ‖physicalHeatSmoothedKernel hr (Q z) (p,q)‖ ≤
      A/blockScale w*(N*edge β w p q)) (p q : UnitTorus) (S : Set UnitTorus) :
    EntryPrice (Twin.law μ₀ (rawInfo W S).le) hr (twinGap Q) p q
      (2*(A/blockScale w*(N*edge β w p q))) := by
  let E := A/blockScale w*(N*edge β w p q)
  have hp := zero_lt_one.trans_le hn
  have he : 0 ≤ E := by unfold E blockScale Source.edge; positivity
  have hg : Bound μ₀ 4 (fun _ => E) E :=
    Bound.constant (show ‖E‖ ≤ E from (Real.norm_of_nonneg he).le)
  have hb : EntryPrice μ₀ hr Q p q E :=
    hg.major (Bound.measured (h.size p q)) (.of_forall fun z =>
      (hd p q z).trans_eq (Real.norm_of_nonneg he).symm)
  have hv := Twin.difference hb (by decide) (rawInfo W S).le
  simp only [EntryPrice,twinGap,physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,
    inner_sub_right] at hv ⊢
  exact hv

end Critical.LinearFlow.Meter
