import Critical.TransitArcMotionAcross

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcMotionApplySeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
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



omit [StandardBorelSpace Ω] in
theorem motion_gap_strong (hu : StronglyMeasurable U) (hv : StronglyMeasurable V)
    (hq : StronglyMeasurable Q) : StronglyMeasurable (motionGap X U V Q) := by
  have hh : StronglyMeasurable (twinGap V) :=
    (hv.comp_measurable measurable_fst).sub (hv.comp_measurable measurable_snd)
  have he : StronglyMeasurable (twinGap Q) :=
    (hq.comp_measurable measurable_fst).sub (hq.comp_measurable measurable_snd)
  have h₁ := (motion_right_strong (X:=X) hu hq).comp_measurable
    (show Measurable (fun z : (ℕ → Ω) × (ℕ → Ω) => z.1) from measurable_fst)
  have h₂ := (motion_left_strong (X:=X) hu hq).comp_measurable
    (show Measurable (fun z : (ℕ → Ω) × (ℕ → Ω) => z.2) from measurable_snd)
  have hm : StronglyMeasurable (fun _ : (ℕ → Ω) × (ℕ → Ω) => X) := stronglyMeasurable_const
  exact (he.add ((h₁.mul hm).mul hh)).add ((hh.mul hm).mul h₂)

variable {L₀ : ℝ}

theorem OuterUse.motion_local (e : OuterUse d t w δ B D β γ K)
    (h : Secure d t a (t/δ)) (g : Secure d t a' (t/δ))
    (hs : StronglyMeasurable Q) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hf : ∀ i j, EntryPrice μ₀ hr' Q i j A)
    (u : MotionRule (β/2) F₀)
    (v : MotionStable W hr' (reaction d t a) w L₀ H c)
    (hh : 0 ≤ H) (hR : L₀*w ≤ R) (hR' : 0 ≤ R)
    (hp : dist p₀ x ≤ R/64) (hq : dist q₀ x ≤ R/64)
    (hb : Across (Twin.law μ₀ (rawInfo W (Metric.closedBall x (R/4))).le)
      hr' (twinGap Q) p₀ q₀ w γ C) :
    EntryPrice (Twin.law μ₀ (rawInfo W (Metric.closedBall x (R/4))).le)
      hr' (twinGap (moved d t a Q a')) p₀ q₀
      (K*(C + 2*F₀*((2*D+H)*Real.exp (-min (c/2) (γ/64)*(R/w)))*(K*A))) := by
  have hg := e.rule.positive
  have hd := e.base.pos
  have hk := e.rule.pos
  have h₀ := u.pos
  have h₁ := v.site e.pos e.base.decay hd hh hg (fun z => e.samples h z hr')
    h.symmetric hR hR' hp
  have h₂ := v.site e.pos e.base.decay hd hh hg (fun z => e.samples h z hr')
    h.symmetric hR hR' hq
  have h₃ := u.across e.pos e.small e.scale e.time h.small g.small hg
    (mul_nonneg hk hA) (e.strong g) (e.strong h) hs (e.halves h.small g hs hA hf) h₁ h₂ hb
  rw [h.moved_gap g]
  exact e.rule.pass e.pos e.small e.scale e.time hr' h.small g.small
    ((e.strong g).comp_measurable measurable_fst) ((e.strong g).comp_measurable measurable_snd)
    (motion_gap_strong (e.strong g) (e.strong h) hs)
    (fun z => e.samples g z.1 hr') (fun z => e.samples g z.2 hr') (by positivity) h₃

end Critical.LinearFlow.Meter
