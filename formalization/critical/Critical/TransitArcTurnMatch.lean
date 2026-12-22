import Critical.TransitArcTurnSmall
import Critical.TransitArcTurnValue
import Critical.TransitArcTurnWindows
import Critical.TransitArcJetGap


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcTurnMatchInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance arcTurnMatchTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge

local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}

open Outer.Residual
variable {E : Set (ℕ → Ω)}

open scoped ComplexConjugate

local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

namespace Room
open Cubic (Channels readings commonGap)
open Cubic.Warm
variable {x : State} (h : s.Room (-A,x,0)) (hw : ∀ᶠ u in 𝓝 (-A,x,(0:State)), s.Room u)
local notation "τ₀" => s.grid.logPoint (j+1)


open Tangent.Even
variable {U V : (ℕ → Ω) → Op} {c γ : ℝ}


variable {d₀ : Shot.MotionData s U} {d₁ : Shot.MotionData s V}

def LevelPrice (h : s.Room (-A,x,0)) (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (v : Input) (b : ℝ) :=
  ∀ (U : (ℕ → Ω) → Op) (a : ℝ) (p : Ends),
    Capped ν₀ 4 (h.adjustedForm U a hj hy v (Cubic.Warm.sample p)).value
      (Real.exp (b*A)/radiusTime y^3)

theorem level_price {D c u : ℝ} (hd : DuoOrdinary W φ m B J R D c N)
    (p : Fit N A θ) (hi : MeanPath.Interior (s.sample x) P R u)
    (hx : Trajectory.Body.Safe β J A x) (hj : j < s.grid.k) (hy : y ∈ s.grid.arc j)
    (hl : -A ≤ y) (hu : y < -β*A) (hb : 0 ≤ b*A) :
    h.LevelPrice hj.le hy v b := by
  intro U a z
  have he := (hd p hi hx h hj hy hl hu (η:=0) le_rfl le_rfl le_rfl U a v z).entry.capped
  have hh : 1 ≤ N := p.positive.le
  have hs := Alarm.Mass.pos y
  have h₀ : Cubic.Warm.reach N ≤ Real.sqrt N := by
    rw [Cubic.Warm.reach,Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hh (by norm_num)
  have hn := zero_lt_one.trans_le hh
  have hg : Cubic.Warm.reach N * (1/Real.sqrt N) ≤ 1 := by
    rw [← mul_div_assoc,mul_one]
    exact (div_le_one (by positivity)).mpr h₀
  refine he.mono ((div_le_self (by unfold Cubic.Warm.reach;positivity)
    (by norm_num : (1:ℝ) ≤ 2)).trans ?_)
  exact div_le_div_of_nonneg_right (hg.trans (Real.one_le_exp_iff.mpr hb)) (by positivity)

include hw in
theorem turn_small (hj : j+1 < s.grid.k) (hr : Board.ReadySwitch s)
    (hπ : 2*Real.pi*Real.sqrt (s.grid.t (j+1)) ≤ 1) (hv : QuietValue s b)
    (hp : h.MarkedPanel (Nat.lt_of_succ_lt hj) γ) (hq : QuietBudget β (2*b) A C γ)
    (hσ : 0 ≤ σ) (hb : 0 ≤ b*A) (hs : h.QuietSwitch j (2*b))
    (hm : h.MatchedSwitch (Nat.lt_of_succ_lt hj) v σ b C)
    (h₀ : h.LevelPrice (Nat.lt_of_succ_lt hj).le (s.grid.arc_right j) v b)
    (h₁ : h.LevelPrice hj.le (s.grid.arc_left (j+1)) v b)
    (ht : 162*Real.exp (-b*A) ≤ (1/N^10)^4) :
    SmallChange ν₀ (h.heatedForm (Nat.lt_of_succ_lt hj).le (s.grid.arc_right j) v)
      (h.heatedForm hj.le (s.grid.arc_left (j+1)) v) (radiusTime (τ₀)) N σ := by
  obtain ⟨U,V,d₀,d₁,c,hx,hy,hu,hv₁⟩ := hm
  let k := Nat.lt_of_succ_lt hj
  let X := h.adjustedForm U c k.le (s.grid.arc_right j) v
  let Y := h.adjustedForm V c hj.le (s.grid.arc_left (j+1)) v
  have ha := h.form_calibrated U c hw k.le (s.grid.arc_right j) v
  have hb₁ := h.form_calibrated V c hw hj.le (s.grid.arc_left (j+1)) v
  have he : SmallChange ν₀ X Y (radiusTime (τ₀)) N σ := by
    refine crossing_small hb (Alarm.Mass.pos _) hσ ht ?_
    intro p
    obtain ⟨E,hE,hp₀,hp₁⟩ := hs p
    exact sparse_crossing hb hE hp₀ (Alarm.Mass.pos _) hσ
      ((ha _).correct hx).1 ((hb₁ _).correct hy).1
      (h₀ U c p) (h₁ V c p) (hv₁.before p) (hv₁.after p)
      (hv h hj hπ rfl _ _ p U V c v (fun z hz => (hp₁ z hz).2.1))
      (h.muted_switch k hr hp hq hσ hu p hp₁)
  have hx₀ (p) := (ha p).value
  have hy₀ (p) := (hb₁ p).value
  have hx₂ (p q) := (ha p).second hx (ha q)
  have hy₂ (p q) := (hb₁ p).second hy (hb₁ q)
  have hx₃ (p q z) := (ha p).third hx (ha q) (ha z)
  have hy₃ (p q z) := (hb₁ p).third hy (hb₁ q) (hb₁ z)
  constructor
  · intro p q
    unfold raw₂
    simp only [hx₀,hy₀]
    exact he.plain p q
  · intro p q
    unfold pulse₂
    rw [hx₂,hy₂]
    exact he.pair p q
  intro p q z
  unfold pulse₃
  rw [hx₃,hy₃]
  exact he.triple p q z

end Room
end Gauge
end Critical.Shield.Method.Vary
