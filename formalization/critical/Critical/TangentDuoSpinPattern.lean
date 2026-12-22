import Critical.SpatialRestartOrbitTerminalDriver
import Critical.TangentThermalSlotEvents
import Critical.AnnulusFreeGradientCharges

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinPatternInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1080000
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal

open Shot TwoLoop.Return.Difference Tangent.Match
variable {i : ℕ} {X : Column} {g H : ℝ}


open Cubic.Feed (duoScale)
local notation "Atom" => UnitTorus × UnitTorus

open Shot.Backheat Shot.Thermal Room Even Board
local notation "Op" => UnitTorusOperator
variable {c κ : ℝ}


open FreeSum
local notation "last" => s.grid.firstFace (-β*A)
local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
local notation "pairs₀" => FlatTape.pairSet b.grid b.ready h


open Lens.Annular LinearFlow.Meter Even.Pieces
open scoped Classical


local notation "L₁" => annulus A θ
local instance duoSpinPatternSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinPatternBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows

open Room (GradientCharges sandwiched)
local notation "ε₁" => Real.exp (-256*((historyExponent m+62)*A))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem spin_gradient (hd : DecisionJets W φ m B) (k : ℕ) (hk : k ≤ s.grid.k) :
    ∀ᵐ z ∂ν₀, z ∈ h.safe k → ∀ d : D₁, ∀ (a : Contact (ℕ → Ω) β) {t : ℝ} (ht : 0 < t)
      {κ r C : ℝ} {F : ℕ → ℝ}, 0 ≤ κ → 0 < r → h.ColumnPrices a k z ht κ r C F →
      ∀ p : Atom,
      ‖physicalHeatSmoothedKernel ht (sandwiched a z (h.jointRate (π₁) k z d)) p‖ ≤
        (a.base^2)⁻¹ * h.weighted_fee (π₁) k z d (4*κ) r p.2 C F *
          Real.exp (-(8*κ)*(dist p.1 p.2/r)) := by
  filter_upwards [h.weighted_noise (π₁) hk] with z hz
  intro he d a t ht κ r C F hκ hr hcol p
  rw [← (hd h hk).2.1] at he
  rw [Room.sandwiched_norm,← (hd h hk).2.2 ((last)+1) z,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hw := hz (h.frozenSafe_good he) d (by positivity : 0 ≤ 4*κ) hr
    (hcol.plain p.2) (hcol.plain p.1) (fun i hi => hcol.early i hi p.2)
    (fun i hi => hcol.early i hi p.1)
  rw [show 2*(4*κ) = 8*κ by ring,dist_comm p.2 p.1] at hw
  exact hw

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem spin_at_scale {x r c s : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c)
    (hr : 0 < r) (hs : 0 < s) (h : r ≤ 2*s) :
    Real.exp (-(2*c)*(x/r)) ≤ Real.exp (-c*(x/s)) := by
  apply Real.exp_le_exp.mpr
  rw [neg_mul,neg_mul,neg_le_neg_iff,← mul_div_assoc,← mul_div_assoc]
  apply (div_le_div_iff₀ hs hr).mpr
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hc hx)]

def SpinUniform (i : ℕ) (g κ Y δ : ℝ) : Prop :=
  ∀ (hi : i < endIndex) (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000),
    letI := b.turn_pos hi
    let v := b.turnView hi hl hu
    ∀ t : UnitTorus, ∃ S : Set (ℕ → Ω), MeasurableSet S ∧ (ν₀).real S ≤ δ ∧
      ∀ᵐ z ∂ν₀, z ∉ S → v.Pattern t D₀ g κ Y (b.turnTest i z)

def SpinGradientBound (i : ℕ) (g κ Y δ : ℝ) : Prop :=
  ∀ hi : i < endIndex,
    let r := b.grid.scale i
    let L := (c₁)*Real.log A/(b.grid.cells ⟨i,hi⟩:ℝ)
    ∃ S : Set (ℕ → Ω), MeasurableSet S ∧ (ν₀).real S ≤ δ ∧
      ∀ᵐ z ∂ν₀, z ∉ S → z ∈ h.safe ((level) i) ∧
        Nonempty (h.GradientCharges (π₁) ((level) i) z (b.front i)
          (show 0 < (b.front i).S/16 by linarith only [(b.front i).positive])
          (2*κ) r (g*Y/r^6) (fun x u => beams ((last)+1) x (L/16) u) (L/8))

def SpinGradient (i : ℕ) (g κ Y : ℝ) : Prop :=
  b.SpinGradientBound i g κ Y (ε₁)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_uniform (hd : DecisionJets W φ m B)
    {Y δ : ℝ} (hg : 0 ≤ g) (ht : 1 ≤ Real.log A) (hk : 0 < κ)
    (hsrc : b.SpinGradientBound i g κ Y δ) (hY : 0 ≤ Y) :
    b.SpinUniform i g κ Y δ := by
  intro hi hl hu
  letI := b.turn_pos hi
  let v := b.turnView hi hl hu
  let r := b.grid.scale i
  let n := b.grid.cells ⟨i,hi⟩
  let L := (c₁)*Real.log A/(n:ℝ)
  let r' := 1/(n:ℝ)
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos _
  have hr : 0 < r := Real.exp_pos _
  have hr' : 0 < r' := one_div_pos.mpr hn
  have he : r' ≤ r := (div_le_iff₀' hn).mpr (b.turn_spacing hi).1
  have hc' : r ≤ 2*r' := by
    change r ≤ 2*(1/(n:ℝ))
    rw [←mul_div_assoc,mul_one]
    exact (le_div_iff₀' hn).mpr (b.turn_spacing hi).2
  have hL : 2*r ≤ L/8 := by
    have hh := le_mul_of_one_le_right (show 0 ≤ c₁ by positivity) ht
    refine (mul_le_mul_of_nonneg_left hc' (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    unfold L r'
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8)]
    rw [← mul_div_assoc,← mul_div_assoc,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith only [hh,abs_nonneg D₀]) hn.le
  have h₀ : (level) i ≤ s.grid.k := (s.flat_shot b.grid i).bound
  have ht' : 0 < v.old/16 := by linarith only [v.active]
  have hP : g*Y/r^6 ≤ g*Y/r'^6 :=
    div_le_div_of_nonneg_left (mul_nonneg hg hY) (by positivity)
      (pow_le_pow_left₀ hr'.le he _)
  obtain ⟨S,hS,hμ,hz⟩ := hsrc hi
  dsimp only
  intro t
  refine ⟨S,hS,hμ,?_⟩
  filter_upwards [hz,spin_gradient (h:=h) hd _ h₀] with z h₁ h₂
  intro he'
  obtain ⟨hs,⟨d⟩⟩ := h₁ he'
  have hu₀ := h₂ hs
  have hp : 0 ≤ g*Y/r^6 := by positivity
  have hk' : 0 ≤ 2*κ := by positivity
  constructor
  · intro u p
    have h₃ := (hu₀ u (b.front i) ht' hk' hr d.columns p).trans
      (h.fee_direct_decay (π₁) u d.C d.F hk' hr (by positivity) (by positivity)
        p.1 p.2 (d.total u))
    refine (Complex.abs_re_le_norm _).trans (h₃.trans ?_)
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hP (norm_nonneg u))
      (spin_at_scale (x:=dist p.1 p.2) dist_nonneg hk' hr hr' hc') (Real.exp_pos _).le (by positivity)).trans_eq ?_
    rw [div_mul_eq_mul_div]
  intro j l hj u p hp'
  have hb : 2 ≤ dist (tile t j) (tile t l)/r :=
    (le_div_iff₀ hr).mpr (hL.trans hj.le)
  let U := beams ((last)+1) (tile t j) (L/16) u
  have h₃ := (hu₀ U (b.front i) ht' hk' hr d.columns p).trans
    (h.fee_remote_decay (π₁) U d.C d.F hk' hr (by positivity) (by positivity)
      hb (hp'.le.trans (div_le_div_of_nonneg_right he (by norm_num)))
      (d.far (tile t j) (tile t l) hj u))
  refine (Complex.abs_re_le_norm _).trans (h₃.trans ?_)
  have h₄ := mul_le_mul (mul_le_mul_of_nonneg_right hP (norm_nonneg u))
    (spin_at_scale (dist_nonneg (x:=tile t j) (y:=tile t l)) hk.le hr hr' hc')
    (Real.exp_pos _).le (by positivity)
  refine (mul_le_mul h₄ (spin_at_scale (dist_nonneg (x:=p.1) (y:=p.2)) hk.le hr hr' hc')
    (Real.exp_pos _).le (by positivity)).trans_eq ?_
  unfold FreeSum.separation r' n
  ring

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_patterns (hd : DecisionJets W φ m B)
    {Y : ℝ} (hg : 0 ≤ g) (ht : 1 ≤ Real.log A) (hk : 0 < κ)
    (hc : decayPrice (div_pos hk (by norm_num : (0:ℝ) < 128)) ≤ A)
    (hM : 24 ≤ κ*D₀) (hY : 0 ≤ Y) (ha : Y ≤ A/16) (hq : Y ≤ Q₀)
    (hsrc : b.SpinGradient i g κ Y) :
    b.SpinPatterns i g := by
  intro hi hl hu
  letI := b.turn_pos hi
  filter_upwards with t
  exact ⟨κ,Y,hk,hc,hM,hY,ha,hq,b.spin_uniform hd hg ht hk hsrc hY hi hl hu t⟩

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
