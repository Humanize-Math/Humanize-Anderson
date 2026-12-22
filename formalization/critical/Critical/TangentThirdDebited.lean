import Critical.TangentThirdGuard

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchFourthCubicOutputInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchFourthCubicOutputTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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


local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1
open Tangent.Cubic (System Slot Price charge)

open Outer.Residual.ThirdLocal
open Tangent.Cubic (triple_swap triple_tail FiniteSlot)
variable (p h)

def Direct (v : Input) (C : ℝ) :=
  ∃ χ : I → I → (ℕ → Ω) → ℂ,
    (∀ i j, p.directPair h v i j =ᵐ[ν₀] χ i j) ∧
    (∀ i j, InFourth (ν₁) (χ i j)) ∧
    (∀ i j, ClipFee (ν₁) (E₀) (χ i j) (Real.exp (-20*A)*tollWeight (c₀).S j)) ∧
    Price (c₀).S C (assembled (ν₁) (c₀).field χ)

theorem readings_eq (σ : ℝ) (X : Bloc) :
    (p.channels h σ).readings (ν₀) X =
      assembled (ν₁) (c₀).field (fun i j => (p.channels h σ).change i j X) := by
  ext1 k
  simp only [System.readings,Tangent.Cubic.third,Tangent.Cubic.d3,System.channels,assembled]
  rw [triple_swap (ν₀) ((p.channels h σ).change 0 k X),
    triple_swap (ν₀) ((p.channels h σ).change k 0 X),
    triple_tail (ν₀) _ ((p.channels h σ).change k 0 X)]
  rfl

variable {p h} {U : ℝ}

theorem bounded_note (hg : Guard (c₀) A) (i j : I) :
    Quart (ν₁) (note (c₀).field i j) (Real.exp (4*A)) := by
  refine Quart.of_uniform (Real.exp_pos _).le
    ((innerSL ℂ (e i)).measurable.comp ((c₀).field_meas (e j))) (.of_forall fun z => ?_)
  refine (norm_inner_le_norm _ _).trans ?_
  rw [(torusOperatorMode_orthonormal 1).norm_eq_one,one_mul]
  exact hg.field _ _

theorem Direct.price (hd : p.Direct h v C)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hg : Guard (c₀) A)
    (he : Early h p.bound p.arc v t) {X : Bloc} (hv : forward σ w.2.1.2.1 X = v) :
    Price (c₀).S (C+t^(-240:ℤ)+Real.exp (-A)) ((p.channels h σ).readings (ν₀) X) := by
  obtain ⟨F,hF,hf,hq,hp⟩ := hd
  obtain ⟨G,hG,hr,ht⟩ := he
  let χ (i j : I) := (p.channels h σ).change i j X
  have ha := hg.large
  have hb (i j : I) : χ i j =ᵐ[ν₀]
      (E₀).indicator (F i j) - (E₀).indicator (p.pastPair h v i j) := by
    filter_upwards [p.split_channel h σ hw X hv i j,hF i j] with z hz hz'
    change (p.channels h σ).change i j X z = _
    rw [hz,Pi.sub_apply,Pi.sub_apply]
    by_cases h₁ : z ∈ E₀ <;> simp only [h₁,hz',indicator,ite_true,ite_false,not_false_eq_true]
  have hx (i j : I) : Paid (ν₁) (fun z => ‖χ i j z-(F-G) i j z‖^2)
      ((Real.exp (-18*A)*tollWeight (c₀).S j)^2) := by
    have hu := toll_one (c₀).positive j
    apply (hq i j).total (hb i j) (hr i j)
      ((Real.exp_le_exp.mpr (by linarith only [ha] : -100*A ≤ -20*A)).trans
      (le_mul_of_one_le_right (Real.exp_pos _).le hu)) (Real.exp_pos _).le
    · rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans hu)
      have hh : 2 ≤ Real.exp (2*A) := by linarith only [ha,Real.add_one_le_exp (2*A)]
      exact (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq
        (by rw [← Real.exp_add];congr 1;ring)
  have hh := p.channels_good h σ hw
  have hh' (i j) : FiniteSlot (ν₀) (note (c₀).field i j) := hh.values i j
  rw [p.readings_eq]
  have h₀ := debit_price hh' (bounded_note (p:=p) hg) (χ:=χ)
    (fun i j => hh.responses i j X) hf hG (Real.exp_pos _).le (c₀).positive hx hp ht
  exact h₀.weaken (add_le_add le_rfl (clip_numerical (by linarith only [ha]) (c₀).positive hg.low))
end Shot
end Gauge
end Critical.Shield.Method.Vary
