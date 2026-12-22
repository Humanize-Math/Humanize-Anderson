import PaperAlignment.ShapeReadSign
import PaperAlignment.ShapeReadNoise
import Critical.OriginTouchMixture

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance segSharpBill : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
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
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge

namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P
open Shot Outer

theorem signed_bill_sharp (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (B : ℝ) :
    ∀ᶠ N in atTop, ∀ {φ : UnitTorusMollifier} {A θ : ℝ} (s : Gauge W φ m B A), Fit N A θ →
    ∀ j < s.grid.k, s.grid.t j ≤ Tangent.Radii.radius N A θ 0 ^ 2 →
    let R := (root N)^(-191:ℤ)
    let R' := 2*allowance β A*Real.exp (-(β/2)*A)
    (R+R)+signedGain m j*(R'+R') ≤ (root N)^(-190:ℤ) := by
  let G := crudeGain m / gateRate m switch_exists.choose
  obtain ⟨L,hL⟩ := eventually_atTop.1 ((allowance_top q.beta).eventually (eventually_ge_atTop G))
  have hb := q.beta
  filter_upwards [shape_gain_allowance W m B,eventually_ge_atTop L,
      short_exp (by positivity : 0 < β/4),grows.eventually (eventually_ge_atTop (6:ℝ))]
    with N hg hn hs hx
  intro φ A θ s p j hj ht R R'
  let X := allowance β A
  have hp := s.pos
  have hy : 0 < X := Real.exp_pos _
  have hx' : 1 ≤ root N := by linarith only [hx]
  have hw := zero_lt_one.trans_le hx'
  have h₀ : signedGain m j ≤ X^2 := by
    rw [sq]
    exact mul_le_mul (hL A (hn.trans p.low)) (hg s p j hj ht)
      (pow_nonneg (add_nonneg zero_le_one (chordGain_nonneg m)) j) hy.le
  have hu : X^3 * Real.exp (-(β/2)*A) ≤ R := by
    refine le_trans ?_ ((hs p.low).le.trans
      (zpow_le_zpow_right₀ hx' (by decide : (-200:ℤ) ≤ -191)))
    unfold X allowance
    rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
    norm_num
    linarith only [mul_pos hb hp]
  have hr : 0 ≤ R := by unfold R; positivity
  have hr' : 0 ≤ R' := by unfold R'; have : 0 < allowance β A := hy; positivity
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right h₀ (add_nonneg hr' hr'))).trans ?_
  have hi := mul_le_mul_of_nonneg_left hx hr
  have he : R*root N = root N ^ (-190:ℤ) := by
    unfold R
    rw [← zpow_add_one₀ hw.ne']
    rfl
  change _ + X^2*((2*X*Real.exp (-(β/2)*A))+(2*X*Real.exp (-(β/2)*A))) ≤ _
  linarith only [hu,hi,he]

end Room
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body TwoLoop.Return.FinitePart
open scoped FixedMass NNReal InnerProductSpace
local instance segReceiptPrice : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 725000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N B : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body


namespace ShapeGauges
open MeanPath VaryMatrix Gauge
local notation "Input" => ℝ × State × State
local notation "Shape" => Set.Icc (0:ℝ) 1
variable {A : ℝ} {w u : Input} {j : ℕ}
  {F : ShapeGauges W φ ψ m B A} {r₀ r₁ : Shape} {rₐ rᵦ : ℕ → Shape}
  {a b : ℕ → Input} {θ : ℕ → ℝ} {v : Input}
open Tangent Gauge.Shot
open Outer.Residual
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "s₀" => (F.pinned r₀)
variable {y l R L K C J M τ σ ρ κ : ℝ} {E : Set (ℕ → Ω)}
  {x x' : UnitTorus} {f g : H}

open Tangent.Match Tangent.Radii Tangent.Origin TwoLoop.Physical
open Gauge.Room Outer.Modulation Alarm.OffBall.Collar Outer
local notation "ν₁" => Seed.product P


local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1
variable (h : (F.pinned r₀).Room w)


open scoped ComplexConjugate
variable (p : (F.pinned r₀).Shot y)
local notation "c₀" => h.contact p.bound p.arc
local notation "k₀" => F.grid.firstFace y

open Outer.Residual.Touch

theorem signed_receipts (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (hprof : m.Profiles)
    (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {F : ShapeGauges W φ ψ m B A} {r₀ : Shape} {w : Input}
    (hw : ∀ᶠ u in 𝓝 w, (F.pinned r₀).Room u) (p : Fit N A θ), w ∈ Plate β J A →
    let s := F.pinned r₀
    let h := hw.self_of_nhds
    let r := s.scheduled p hu (Nat.zero_le _)
    let σ := Tangent.Radii.radius N A θ 0
    let j := s.grid.firstFace (Real.log σ)
    h.Activation j (Real.exp (-β*A)) → (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-100*A) →
    Receipt (Seed.product P) (σ^2) (root N^(-190:ℤ))
        (fun z => (((h.safe j).indicator (fun z => (signedInsertion r h 0 z).re) z:ℝ):ℂ)) ∧
      Receipt (Seed.product P) (σ^2) (root N^(-190:ℤ))
        (fun z => ((r.velocityMode h (scalarMove σ) z : ℝ):ℂ)) := by
  have hb : β ≤ 1 := by linarith only [hu]
  filter_upwards [signed_mode W φ ψ m hprof B J hu,
    segment_velocity_columns W φ ψ m hprof B J hu,
    Room.signed_bill W ψ m B J hb,Room.signed_bill W φ m B J hb,Room.signed_bill_sharp W m B,
    Room.all_bill_exp W m B q.beta,Shot.small_radii φ,
    short_exp (half_pos q.beta),grows.eventually (eventually_ge_atTop (4:ℝ))]
    with N he he' h₁ h₂ h₃ h₄ hS h₅ hx
  intro A θ F r₀ w hw p hp s h r σ j ha hs
  have hv : 0 < σ := p.pos (Nat.zero_le _)
  have ht := kinetic_start h r hv
  have hj : j < F.grid.k := Shot.initial_index p hu s
  obtain ⟨hl,hm,-⟩ := hS p
  have hh : F.grid.t j ≤ σ^2 := (F.grid.onArc hj.le r.arc).before.trans_eq ht
  have hx' : 1 ≤ root N := by linarith only [hx]
  have hx₀ := zero_lt_one.trans_le hx'
  have hu' : 3*root N^(-200:ℤ) ≤ root N^(-190:ℤ) := by
    refine (mul_le_mul_of_nonneg_right (by linarith only [hx] : 3 ≤ root N)
      (by positivity : 0 ≤ root N^(-200:ℤ))).trans ?_
    rw [mul_comm,← zpow_add_one₀ hx₀.ne']
    exact zpow_le_zpow_right₀ hx' (by decide)
  constructor
  · apply Receipt.real ((he hw p hp ha hs).relax hu')
    have h₀ := (h₁ h hp p j hj hh hl ha).add (h₂ h hp p j hj hh hl ha)
    have hpaid : Paid (ν₁) (fun z => σ^2*|(h.safe j).indicator
        (fun z => (signedInsertion r h 0 z).re) z|) (root N^(-190:ℤ)) := by
      refine ((h₀.mul (Room.signedGain_nonneg m j)).raise
        ((le_add_of_nonneg_left (by positivity : 0 ≤ root N^(-191:ℤ)+root N^(-191:ℤ))).trans
          (h₃ s p j hj hh))).mono (.of_forall fun z => ?_)
      by_cases hz : z ∈ h.safe j
      · rw [indicator_of_mem hz,abs_mul,abs_of_nonneg (sq_nonneg _),abs_abs]
        have hcost : ‖signedInsertion r h 0 z‖ ≤ _ :=
          h.signed_point (h.shapeJet φ ψ 0 1) hj r.arc hv hl hm ht z
        refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans hcost)
          (sq_nonneg _)).trans ?_
        rw [mul_left_comm (σ^2)]
        exact (signed_charge h j σ z).trans (le_abs_self _)
      rw [indicator_of_not_mem hz,abs_zero,mul_zero,abs_zero]
      exact abs_nonneg _
    simpa only [integral_const_mul] using (le_abs_self _).trans hpaid.integral
  · apply Receipt.real ((he' r₀.property hw p hp ha hs).1.relax hu')
    have hprice := h₄ h p j hj hh ha
    have hc : Paid (ν₁) (h.totalBill σ j) (Real.exp (-(β/2)*A)) :=
      ⟨_,h.totalBill_int σ _,hprice,.of_forall fun z => (abs_of_nonneg (h.totalBill_nn σ _ z)).le⟩
    have hvel := r.velocity_price h hw (scalarMove σ) hj hv hl hm ht hc
      (by filter_upwards with z _
          exact mul_le_of_le_one_right (h.totalBill_nn _ _ z)
            ((mul_le_mul_of_nonneg_left (scalar_weight h σ z) (sq_nonneg _)).trans_eq (by field_simp)))
    have hd : Paid (ν₁) (fun z => σ^2*|r.velocityMode h (scalarMove σ) z|) (root N^(-190:ℤ)) := by
      refine (hvel.raise ((h₅ p.low).le.trans (zpow_le_zpow_right₀ hx' (by decide)))).mono ?_
      filter_upwards with z
      rw [abs_mul,abs_abs,abs_mul]
    simpa only [integral_const_mul] using (le_abs_self _).trans hd.integral

end ShapeGauges
end Critical.Shield.Method.Vary
end
