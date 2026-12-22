import Critical.TangentFourthExpense

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchFourthFieldInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchFourthFieldTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} 



open scoped ComplexConjugate
open Room
namespace Shot



open Outer
variable (p : s.Shot y) (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "k₀" => s.grid.firstFace y

open RollingNoise.Six Outer.Residual.Touch

open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P
local notation "E₀" => h.safe k₀
local notation "X₀" => allowance β A
local notation "D₀" => (q.setup.potential+1)*startFactor B
variable {Y : ℝ} {d₀ : JetSplit φ}

variable {p h} {t : ℝ} {M₀ : (ℕ → Ω) → Op}
local notation "g₀" => h.data.g


local notation "Bloc" => Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1
open TwoLoop.Return.Difference
open TwoLoop.Return.Difference.Fourth (even Estimate)

theorem bare_four
    (hj : s.grid.firstFace y < s.grid.k) (hs : 0 < σ) (ht : (c₀).S=σ^2) :
    Outer.Block.Steady (ν₁) Set.univ 4 σ (prefactor s (c₀).S / (c₀).S) (c₀).bare := by
  let a := c₀
  have ha := a.positive
  obtain ⟨_,_,hc⟩ := prefactor_le s ha
  have hw : Real.sqrt a.S = σ := by rw [ht,Real.sqrt_sq hs.le]
  let hi := s.grid.onArc hj.le p.arc
  have hu : σ ≤ 1 := by
    rw [← hw]
    exact Real.sqrt_le_iff.mpr ⟨zero_le_one,by
      rw [one_pow];exact hi.short.trans (s.grid.stop.symm.trans_le (s.grid.unit s.grid.k le_rfl))⟩
  have hv := q.setup.bound
  have hw' := s.startTime_pos
  have ht' : 0 ≤ q.setup.potential/s.startTime := by positivity
  obtain ⟨b⟩ := Seed.cover hs
  have hp := le_trans (by positivity : 0 ≤ 8000000*(q.setup.potential/s.startTime)) hc
  refine ⟨hp,?_⟩
  intro ds hd
  refine .of_forall fun z => ?_
  have hb : ‖a.bare z‖ ≤ q.setup.potential/s.startTime := by
    rw [Contact.bare,norm_neg]
    exact h.bounded hj.le (restore W z)
  have he : Outer.Modulation.Localized b (a.bare z) (q.setup.potential/s.startTime) := by
    intro i f hf
    have hh := h.face_inside hj z hs.le ((Real.sqrt_le_sqrt hi.before).trans_eq hw) (b.center i) f hf
    refine ⟨?_,((a.bare z).le_opNorm _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))⟩
    rw [Contact.bare,ContinuousLinearMap.neg_apply]
    simpa only [neg_one_smul] using hh.smul (-1)
  have hl : 4000*(q.setup.potential/s.startTime) ≤ prefactor s a.S / a.S :=
    (mul_le_mul_of_nonneg_right (by norm_num : (4000:ℝ) ≤ 8000000) ht').trans hc
  exact (Outer.Block.cell_iter_bound he ht' hs hu le_rfl ds hd).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl (pow_nonneg hs.le _))
      (Fourth.tariff_nonneg _))

theorem field_four (hj : s.grid.firstFace y < s.grid.k) (hs : 0 < σ)
    (ht : (c₀).S=σ^2) (hr : p.liftRows h σ t) :
    Outer.Block.Rows (ν₁) Set.univ 2 4 σ
      (2^4*(prefactor s (c₀).S / (c₀).S)*(1+t^(-45:ℤ))) (c₀).field := by
  have hx := (Outer.Block.Rows.unit (by decide : 0 < 2) hs.le).add
    (show Outer.Block.Rows (ν₁) Set.univ 2 4 σ _ _ from hr) (by decide)
  have hh := (bare_four (p:=p) (h:=h) hj hs ht).mul (by decide) hs.le hx
  have he : (c₀).field = fun z => (c₀).bare z * (1+liftOp (c₀) z) := by
    funext z
    rw [mul_add,mul_one,liftOp,Contact.field,Contact.bare,neg_mul,mul_neg,mul_neg,neg_neg,mul_assoc]
  rw [he]
  exact hh
end Shot
end Gauge
end Critical.Shield.Method.Vary
