import Critical.TransitArcMotionBase
import Critical.TransitArcMotionApply
import Critical.TransitArcMotionFee

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcMotionOutputSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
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

variable {u : Coordinates.Kinetic} {hr' : 0 < t/512}

variable {c H : ℝ} {i : UnitTorus}

variable {U V : (ℕ → Ω) → Op} {X : Op} {F₀ : ℝ}



variable {L₀ : ℝ}

theorem MotionBudget.point (b : MotionBudget D γ K F₀ L₀ H c ξ C α N) (hm : N ≤ M)
    (hw : 0 < w) (hA : 0 ≤ A) (hk : 0 ≤ K) (p q : UnitTorus) :
    K*(A*(N*edge (128*α) w p q)) ≤
      A*(N^C*Real.exp (-α*(dist p q/w))+Real.exp (-M)) ∧
    K*(A*(N*edge (128*α) w p q)) ≤
      A*(Real.exp (C*M)*Real.exp (-α*(dist p q/w))) := by
  have hn := zero_lt_one.trans_le b.scale.large
  have he : edge (128*α) w p q ≤ Real.exp (-α*(dist p q/w)) := by
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg (by linarith only [b.scale.positive])) (div_nonneg dist_nonneg hw.le))
  have hp : K*N ≤ N^C := by linarith only [b.power,mul_nonneg hk hn.le]
  rw [mul_left_comm K,← mul_assoc K]
  constructor
  · exact mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg
      (mul_le_mul hp he (Real.exp_pos _).le (by positivity)) (Real.exp_pos _).le) hA
  exact mul_le_mul_of_nonneg_left (mul_le_mul (b.crude hm) he (Real.exp_pos _).le
    (Real.exp_pos _).le) hA

theorem OuterUse.motion_output (e : OuterUse d t w δ B D β γ K)
    (h : Secure d t a (t/δ)) (g : Secure d t a' (t/δ))
    (hs : StronglyMeasurable Q) (hA : 0 ≤ A) (hm : N ≤ M)
    (u : MotionRule (β/2) F₀)
    (v : MotionStable W hr' (reaction d t a) w L₀ H c) (hh : 0 ≤ H)
    (b : MotionBudget D γ K F₀ L₀ H c ξ C α N)
    (z : BaseMotion W hr' Q w A N ξ C α) :
    TailKernel W hr' (moved d t a Q a') w A N M (ξ/2) C α := by
  have hw := e.pos
  have hn := zero_lt_one.trans_le b.scale.large
  have hb : 0 ≤ A/blockScale w := by unfold blockScale; positivity
  have hf (p q : UnitTorus) := e.motion h.small g hs
    (show 0 ≤ A/blockScale w*(N*edge (128*α) w p q) from
      mul_nonneg hb (mul_nonneg hn.le (Real.exp_pos _).le))
    (z.across_far hw hA hn.le b.scale.positive b.space p q)
  constructor
  · intro p
    have hu := e.motion h.small g hs (by positivity) (z.basic.across b.scale hw hA p.1 p.2)
    apply Bound.mono hu
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left b.scale.price hb
  · intro p q
    exact Bound.mono (hf p q) (b.point hm hw hb e.rule.pos p q).1
  · intro p q
    exact Bound.mono (hf p q) (b.point hm hw hb e.rule.pos p q).2
  intro x R hR p q hp _
  have hid : 128*w ≤ R := (mul_le_mul_of_nonneg_right b.width hw.le).trans hR
  have hpos : 0 ≤ R := (by positivity : 0 ≤ 128*w).trans hid
  by_cases h₀ : R/128 ≤ dist p q
  · have hu := Twin.difference (hf p q) (by decide)
      (rawInfo W (Metric.closedBall x (R/4))).le
    simp only [EntryPrice,physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,
      inner_sub_right] at hu ⊢
    exact Bound.mono hu (b.far hw hb h₀)
  have he := e.motion_local h g hs (by positivity) (by positivity)
    z.basic.size u v hh ((mul_le_mul_of_nonneg_right b.inside hw.le).trans hR) hpos
    (by linarith only [hp,hid,hw]) (by linarith only [h₀,hp,hid,dist_triangle q p x,dist_comm p q])
    (z.across_pair b.scale hw hA hR hp q)
  exact Bound.mono he (b.near hw hb hpos)

end Critical.LinearFlow.Meter
