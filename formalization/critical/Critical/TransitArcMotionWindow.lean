import Critical.TransitArcMotionOutput

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcMotionWindowSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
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


def MotionWindow (δ B L₀ H c C α ξ N : ℝ) : Prop :=
  ∃ D β γ K F, OuterBase δ B D β ∧ OuterRule D β γ K ∧
    MotionRule (β/2) F ∧ MotionBudget D γ K F L₀ H c ξ C α N

theorem motion_windows (hd : 0 < δ) (hb : 0 ≤ B) (hx : 0 < ξ) (hu : ξ ≤ 1) (hc : 0 < c)
    (L₀ H : ℝ) :
    ∃ α₀ > (0:ℝ), ∀ α, 0 < α → α ≤ α₀ → ∀ C, 2 ≤ C →
      ∀ᶠ N in atTop, MotionWindow δ B L₀ H c C α ξ N := by
  obtain ⟨D,β,h⟩ := outer_base hd hb
  obtain ⟨γ,K,g⟩ := outer_rule h.pos h.decay
  obtain ⟨F,hF⟩ := motion_rules (half_pos h.decay)
  obtain ⟨α₀,hα₀,he⟩ := motion_budgets g.positive hc hx hu D K F L₀ H
  refine ⟨α₀,hα₀,?_⟩
  intro α hα h₀ C hC
  filter_upwards [he α hα h₀ C hC] with N hf
  exact ⟨D,β,γ,K,F,h,g,hF,hf⟩

omit [StandardBorelSpace Ω] in
theorem Secure.motion_trans (h : Secure d t u K) (g : Secure d t a' M) (a : Coordinates.Kinetic)
    (Q : (ℕ → Ω) → Op) : moved d t a Q a' = moved d t u (moved d t a Q u) a' := by
  funext z
  have he := transport_trans (U:=screen t u-screen t a) (V:=screen t a'-screen t a)
    (R:=reaction d t u z) (S:=reaction d t a' z)
    (by rw [sub_sub_sub_cancel_right]; exact resolvent_sub (h.solve z).1 (g.solve z).1)
    (by rw [sub_sub_sub_cancel_right]; exact resolvent_sub (g.solve z).1 (h.solve z).1) (Q z)
  rw [sub_sub_sub_cancel_right] at he
  exact he

open Modes

theorem MotionWindow.output (e : MotionWindow δ B L₀ H c C α ξ N)
    (hw : 0 < w) (hu : w ≤ 1) (hπ : 2*Real.pi*w ≤ 1) (ht : w^2 = t)
    {G₀ : KineticMatrix} (hG : matrixCube G₀ (1/8))
    (hD : d.ref.D = (matrixKinetic G₀ hG).D) (hV : ∀ z, Decay.Prepared (d.V z) w B)
    (h : Secure d t u (t/δ)) (g : Secure d t a' (t/δ))
    (hs : ∀ {b : Coordinates.Kinetic}, Secure d t b (t/δ) →
      StronglyMeasurable (reaction d t b))
    (hq : StronglyMeasurable (moved d t a Q u))
    (ha : 0 ≤ A) (hm : N ≤ M) (hh : 0 ≤ H)
    (v : MotionStable W hr' (reaction d t u) w L₀ H c)
    (z : BaseMotion W hr' (moved d t a Q u) w A N ξ C α) :
    TailKernel W hr' (moved d t a Q a') w A N M (ξ/2) C α := by
  obtain ⟨D,β,γ,K,F,hb,hrule,hf,he⟩ := e
  have hh' : OuterUse d t w δ B D β γ K :=
    ⟨hb,hrule,hw,hu,hπ,ht,fun {_} g z hr =>
      hb.sample hw hu hπ ht hG z hr hD (fun {_ _} hf => hV z hf) g,hs⟩
  rw [h.motion_trans g a Q]
  exact hh'.motion_output h g hq ha hm hf v hh he z

end Critical.LinearFlow.Meter
