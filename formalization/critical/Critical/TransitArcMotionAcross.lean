import Critical.TransitArcMotionSite
import Critical.TransitArcMotionRule
import Critical.TransitArcMotionSides

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcMotionAcrossSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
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


private theorem edge_sum {u v l i j : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : u ≤ 1) (hv' : v ≤ 1)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (h₁ : u*(v*l) ≤ C) (h₂ : u*i ≤ B) (h₃ : v*j ≤ B) :
    u*(v*(l+K*j*A+K*i*A)) ≤ C+2*K*B*A := by
  have ht := mul_le_of_le_one_left (mul_nonneg hv hj) hu'
  have ht' := mul_le_of_le_one_left (mul_nonneg hu hi) hv'
  linarith only [h₁,mul_le_mul_of_nonneg_right (ht.trans h₃) (mul_nonneg hK hA),
    mul_le_mul_of_nonneg_right (ht'.trans h₂) (mul_nonneg hK hA)]

theorem MotionRule.across (e : MotionRule β K) (hw : 0 < w) (hu : w ≤ 1)
    (hπ : 2*Real.pi*w ≤ 1) (ht : w^2 = t) (ha : ‖a‖ ≤ 1/8) (ha' : ‖a'‖ ≤ 1/8)
    (hg : 0 < γ) (hA : 0 ≤ A)
    (hU : StronglyMeasurable U) (hV : StronglyMeasurable V) (hQ : StronglyMeasurable Q)
    (hs : MotionSides P hr' (screen t a-screen t a') U Q A)
    (hx : MotionSite (Twin.law μ₀ (rawInfo W S).le) hr' V x w B β γ) (hy : MotionSite (Twin.law μ₀ (rawInfo W S).le) hr' V y w B β γ)
    (hf : Across (Twin.law μ₀ (rawInfo W S).le) hr' (twinGap Q) x y w γ C) :
    Across (Twin.law μ₀ (rawInfo W S).le) hr' (motionGap (screen t a-screen t a') U V Q) x y w γ (C+2*K*B*A) := by
  intro i j
  obtain ⟨l,hl,hl'⟩ := hf i j
  obtain ⟨I,hI,hI',hi⟩ := hx i
  obtain ⟨J,hJ,hJ',hj⟩ := hy j
  have hv : StronglyMeasurable (twinGap V) :=
    (hV.comp_measurable measurable_fst).sub (hV.comp_measurable measurable_snd)
  let Y := screen t a-screen t a'
  have ht₁ : ∀ z l, EntryPrice (Twin.law μ₀ (rawInfo W S).le) hr' (fun v => motionRight Y U Q v.1) z l A :=
    fun z l => Bound.lift (hs.right z l) _ (Twin.first μ₀ (rawInfo W S).le)
  have ht₂ : ∀ z l, EntryPrice (Twin.law μ₀ (rawInfo W S).le) hr' (fun v => motionLeft Y U Q v.2) z l A :=
    fun z l => Bound.lift (hs.left z l) _ (Twin.second μ₀ (rawInfo W S).le)
  have h₁ := e.right (x:=i) (y:=j) hw hu hπ ht hr' ha ha' hv
    ((motion_right_strong (X:=Y) hU hQ).comp_measurable measurable_fst) hA hJ ht₁
    (hj.mono fun _ h => h.2)
  have h₂ := e.left (x:=i) (y:=j) hw hu hπ ht hr' ha ha' hv
    ((motion_left_strong (X:=Y) hU hQ).comp_measurable measurable_snd) hA hI ht₂
    (hi.mono fun _ h => h.1)
  refine ⟨l+K*J*A+K*I*A,?_,edge_sum (Real.exp_pos _).le (Real.exp_pos _).le
    (motion_edge_le hw hg x i) (motion_edge_le hw hg y j) hI hJ e.pos hA hl' hI' hJ'⟩
  have he : EntryPrice (Twin.law μ₀ (rawInfo W S).le) hr' (fun v =>
      twinGap Q v + motionRight Y U Q v.1*Y*twinGap V v) i j (l+K*J*A) :=
    hl.add h₁ (fun _ => rfl)
  exact he.add h₂ (fun _ => rfl)

end Critical.LinearFlow.Meter
