import PaperAlignment.ShapeJumpMoving
import PaperAlignment.ShapeJumpPast
import PaperAlignment.ShapeJumpGuard

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpTransferFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {F₀ : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} {j : ℕ}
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

open Trajectory (direction)
namespace Board
open ShapeGauges
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board (F₀.pinned rₛ) w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData

open Tangent.Match

local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
variable {g H : ℝ} {X : TangentV}

open scoped ENNReal

local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus

variable {k : ℕ}

local notation "endLevel" => F₀.grid.firstFace (-Critical.Budget.a*A)

open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => F₀.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level (F₀.pinned rₛ) N θ k))
local notation "entryOrder" => Board.order (window) (raise)

local instance shapeJumpTransferSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpTransferBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

attribute [local instance] Room.dual
open scoped Classical
local notation "D₀" => Directions (endLevel+1)
variable {lo D : ℕ}

open Shot.Thermal
open Alarm.OffBall.Collar
open Shot
local notation "s₀" => (F₀.pinned rₛ)
local notation "ind" => level (F₀.pinned rₛ) N θ
local notation "π₀" => coord (endLevel+1)
local notation "ℓ₀" => level (F₀.pinned rₛ) N θ k
local notation "Dᵣ" => UnitTorusDomain
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {r : ℕ} {χ : ℝ}
variable {δ : ℝ}
theorem shapeLongEnvelope (hj : j ≤ endIndex) (hl : l < (F₀.pinned rₛ).grid.k)
    (hp : RateProbes (F₀.pinned rₛ) K) {U V : ℝ}
    (hv : ‖kinetic (forward (r₀) w.2.1.2.1 X).2.1‖*(F₀.pinned rₛ).reserve ≤ U)
    (hi : Capped ν₀ 256 (inputJet (h₀) (r₀) X l) V)
    (hf : Capped ν₀ 256 (fedValue d hj X l) V) :
    ∃ Y : (ℕ → Ω) → ℝ, Bound ν₀ 256 Y (sensorCost q K * t₀ * (U+(V+V))) ∧
      ∀ᵐ z ∂ν₀, ∀ x : UnitTorus, d.shapePastSlope hj X l z x ≤ Y z := by
  obtain ⟨Y,hY,hy⟩ := hi.add hf (by decide)
  have hu := (mul_nonneg (norm_nonneg _) (F₀.pinned rₛ).reserve_pos.le).trans hv
  have ht : 0 ≤ sensorCost q K * t₀ := mul_nonneg (sensorCost_nn q K) ((F₀.pinned rₛ).grid.pos (l+1)).le
  have hh := ((Bound.constant (Real.norm_of_nonneg hu).le).add hY.norm (by decide)).scale
    (sensorCost q K * t₀)
  rw [Real.norm_of_nonneg ht] at hh
  refine ⟨_,hh,?_⟩
  filter_upwards [hy] with z hz
  intro x
  exact (h₀).kinetic_sensor (D:=totalMotion d hj X l z) (v:=arcDirectionAt (r₀) w.2.1.2.1 X) hl z hp (hv.trans (le_add_of_nonneg_right (norm_nonneg _)))
    (hz.trans ((Real.le_norm_self _).trans (le_add_of_nonneg_left hu))) x

theorem shapeLongHigh (hj : j ≤ endIndex) (hl : l < (F₀.pinned rₛ).grid.k)
    (hp : RateProbes (F₀.pinned rₛ) K) (hh : ShapeGauges.Move.Full d X 256 H c)
    (hm : sensorCost q K ≤ Real.exp A) (ha : (F₀.pinned rₛ).Account (Real.exp (2*A))) :
    ∃ Y : (ℕ → Ω) → ℝ, Bound ν₀ 256 Y (Real.exp ((c+10)*A)*H) ∧
      ∀ᵐ z ∂ν₀, ∀ x : UnitTorus, d.shapePastSlope hj X l z x ≤ Y z := by
  let v := forward (r₀) w.2.1.2.1 X
  have hc : 0 ≤ Real.exp (c*A)*H := (norm_nonneg v).trans hh.1
  have hv : ‖kinetic v.2.1‖ ≤ ‖v‖ :=
    (norm_snd_le v.2.1.2).trans ((norm_snd_le v.2.1).trans ((norm_fst_le v.2).trans (norm_snd_le v)))
  let b := ‖v‖*(F₀.pinned rₛ).reserve
  have hb : 0 ≤ b := mul_nonneg (norm_nonneg _) (F₀.pinned rₛ).reserve_pos.le
  obtain ⟨Y,hY,hy⟩ := d.shapeLongEnvelope hj hl hp (X:=X)
    (mul_le_mul_of_nonneg_right hv (F₀.pinned rₛ).reserve_pos.le) (hh.2.1 l hl.le) (hh.2.2 hj l hl.le)
  refine ⟨Y,hY.mono ?_,hy⟩
  have ht := (mul_le_of_le_one_right (sensorCost_nn q K) ((F₀.pinned rₛ).grid.unit _ hl)).trans hm
  have hs : (F₀.pinned rₛ).reserve ≤ Real.exp (8*A) := by
    refine ha.reserve.trans_eq ?_
    rw [←Real.exp_nat_mul]
    push_cast
    ring_nf
  have h₁ := mul_le_mul hh.1 hs (F₀.pinned rₛ).reserve_pos.le hc
  have hd := (F₀.pinned rₛ).pos
  have h₂ : Real.exp (8*A)+2 ≤ Real.exp (9*A) := by
    rw [show 9*A=8*A+A by ring,Real.exp_add]
    have h₃ : 3 ≤ Real.exp A := by linarith only [(F₀.pinned rₛ).large,Real.add_one_le_exp A]
    nlinarith only [Real.one_le_exp_iff.mpr (by positivity : 0 ≤ 8*A),h₃]
  refine (mul_le_mul ht (add_le_add h₁ le_rfl) (by exact add_nonneg hb (add_nonneg hc hc))
    (Real.exp_pos _).le).trans ?_
  refine le_trans (b:=Real.exp A*(Real.exp (9*A)*(Real.exp (c*A)*H))) ?_ (le_of_eq ?_)
  · refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right h₂ hc)) (Real.exp_pos _).le
    ring
  rw [←mul_assoc,←mul_assoc,←Real.exp_add,←Real.exp_add]
  ring_nf


theorem shapeFillFull (hj : j < endIndex) (hl : l < level (F₀.pinned rₛ) N θ (j+1))
    (hh : ShapeGauges.Move.Full d X 256 H c)
    (hp : RateProbes (F₀.pinned rₛ) K) (hm : sensorCost q K ≤ Real.exp A)
    (ha : (F₀.pinned rₛ).Account (Real.exp (2*A))) (hb : Real.exp (-A) ≤ (A^32)⁻¹)
    (hr : d.shapePrice hj X l H c) : Guard (d.pointLaw (j+1)) ((h₀).touch l) (d.shapePastSlope hj X l) (2*((A^32)⁻¹*H)) := by
  obtain ⟨E,hE,he,F,hF,h₁,h₂,h₃,h₄⟩ := hr
  have ht := hl.trans_le ((F₀.pinned rₛ).scheduled d.fit d.small hj).bound
  obtain ⟨Y,hY,hy⟩ := d.shapeHighEnvelope hj ht hp hh hm ha
  have hx := (hY.short E he).indicator hE
  let G := fun z => ‖hx.measured.mk _ z‖
  have hg : Measurable G := hx.measured.stronglyMeasurable_mk.measurable.norm
  have hn : ∀ z, 0 ≤ G z := fun z => norm_nonneg _
  refine ⟨fun z y => F z y + G z,hF.add (hg.comp measurable_fst),
    fun z x => add_nonneg (h₁ z x) (hn z),?_,?_,?_⟩
  · intro z
    obtain ⟨b,hb⟩ := h₂ z
    exact ⟨b+G z,fun x => add_le_add (hb x) le_rfl⟩
  · intro x
    have hu : 0 ≤ H := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hh.1) (Real.exp_pos _)
    have hg' := hx.major hg.aestronglyMeasurable (hx.measured.ae_eq_mk.mono fun z hz => by
      change ‖‖hx.measured.mk _ z‖‖ ≤ _
      rw [norm_norm,←hz])
    refine ((h₃ x).add (hg'.mono_measure Measure.restrict_le_self) (by decide)).mono ?_
    rw [two_mul]
    refine add_le_add le_rfl ?_
    rw [mul_right_comm _ H,←Real.exp_add,show (c+10)*A + -((c+11)*A) = -A by ring]
    exact mul_le_mul_of_nonneg_right hb hu
  · filter_upwards [h₄,ae_restrict_of_ae hy,ae_restrict_of_ae hx.measured.ae_eq_mk]
      with z hz hz' hmk
    intro x h₅
    by_cases h : z ∈ E
    · refine (hz' x).trans ((le_abs_self _).trans ?_)
      refine (le_of_eq ?_).trans (le_add_of_nonneg_left (h₁ z x))
      unfold G
      rw [←hmk,indicator_of_mem h,Real.norm_eq_abs]
    exact (hz x ⟨h₅,h⟩).trans (le_add_of_nonneg_right (hn _))


theorem shapeSensorChange (hk : k ≤ endIndex) (hi : i ≤ k) (X : TangentV) (hl : l < (F₀.pinned rₛ).grid.k)
    (z : ℕ → Ω) (x : UnitTorus) :
    d.shapePastSlope (hi.trans hk) X l z x ≤
      d.shapePastSlope hk X l z x + d.shapeMovingRate hk X hi l z x := by
  let T := totalMotion d (hi.trans hk) X l z
  let U := fedValue d hk X l z - fedValue d (hi.trans hk) X l z
  let v := arcDirectionAt (r₀) w.2.1.2.1 X
  have h₁ : totalMotion d hk X l z = T+U := by
    unfold T U totalMotion
    abel
  have h₂ : (h₀).frozenVectorRate l z v (T+U) x =
      (h₀).frozenVectorRate l z v T x + (h₀).frozenVectorRate l z 0 U x :=
    funext fun _ => (h₀).frozen_slope_add hl z _ _ _ _ _
  unfold shapePastSlope shapeMovingRate
  simp only [(h₀).vectorRate_sensor hl]
  rw [h₁,h₂]
  have he := norm_sub_le ((h₀).frozenVectorRate l z v T x +
    (h₀).frozenVectorRate l z 0 U x) ((h₀).frozenVectorRate l z 0 U x)
  rw [add_sub_cancel_right] at he
  exact he

private theorem shapeTransferFee {A : ℝ} (ha : 1 ≤ A) (he : 8 ≤ δ*A) (hh : 0 ≤ H) :
    (2*((A^32)⁻¹*H)+Real.exp (δ*A/2)*H) + Real.exp (-A)*H ≤ Real.exp (δ*A)*H := by
  have hn : (A^32)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith only [ha]))
  have hf : 4 ≤ Real.exp (δ*A/2) := by
    linarith only [Real.add_one_le_exp (δ*A/2),he]
  rw [← mul_assoc,←add_mul,←add_mul]
  apply mul_le_mul_of_nonneg_right _ hh
  have hu : Real.exp (-A) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [ha])
  conv_rhs => rw [show δ*A=δ*A/2+δ*A/2 by ring,Real.exp_add]
  nlinarith only [hn,hf,hu]

theorem shapeLagged (hk : k < endIndex) (hi : i ≤ k+1) (hl : l < level (F₀.pinned rₛ) N θ (k+1))
    (hh : Move.Full d X 256 H c)
    (hp : RateProbes (F₀.pinned rₛ) K) (hm : sensorCost q K ≤ Real.exp A)
    (ha : (F₀.pinned rₛ).Account (Real.exp (2*A))) (hb : Real.exp (-A) ≤ (A^32)⁻¹)
    (hA : 8 ≤ δ*A) (hr : d.shapePrice hk X l H c)
    (hE : MeasurableSet E) (he : (ν₀).real E ≤ Real.exp (-256*((c+11)*A)))
    (hs : Guard (d.pointLaw (k+1)) (fun x => (h₀).touch l x \ E)
      (d.shapeMovingRate hk X hi l) (Real.exp (δ*A/2)*H)) :
    Guard (d.pointLaw (k+1)) ((h₀).touch l)
      (d.shapePastSlope (hi.trans hk) X l) (Real.exp (δ*A)*H) := by
  have hn : Guard (d.pointLaw (k+1)) (fun x => (h₀).touch l x \ E)
      (d.shapePastSlope hk X l) (2*((A^32)⁻¹*H)) := by
    obtain ⟨F,hF,hg,hu,hv,hw⟩ := d.shapeFillFull hk hl hh hp hm ha hb hr
    exact ⟨F,hF,hg,hu,hv,hw.mono fun _ hz x hx => hz x hx.1⟩
  obtain ⟨F,hF,h₁,h₂,h₃,h₄⟩ := hn.add hs
  have ht := hl.trans_le ((F₀.pinned rₛ).scheduled d.fit d.small hk).bound
  obtain ⟨Y,hY,hy⟩ := d.shapeLongHigh (hi.trans hk) ht hp hh hm ha
  have hx := (hY.short E he).indicator hE
  let G := fun z => ‖hx.measured.mk _ z‖
  have hg : Measurable G := hx.measured.stronglyMeasurable_mk.measurable.norm
  have hn : ∀ z, 0 ≤ G z := fun z => norm_nonneg _
  refine ⟨fun z y => F z y + G z,hF.add (hg.comp measurable_fst),
    fun z x => add_nonneg (h₁ z x) (hn z),?_,?_,?_⟩
  · intro z
    obtain ⟨b,hb⟩ := h₂ z
    exact ⟨b+G z,fun x => add_le_add (hb x) le_rfl⟩
  · intro x
    have hu : 0 ≤ H := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hh.1) (Real.exp_pos _)
    have hg' := hx.major hg.aestronglyMeasurable (hx.measured.ae_eq_mk.mono fun z hz => by
      change ‖‖hx.measured.mk _ z‖‖ ≤ _
      rw [norm_norm,←hz])
    refine ((h₃ x).add (hg'.mono_measure Measure.restrict_le_self) (by decide)).mono ?_
    refine le_trans (add_le_add le_rfl ?_) (shapeTransferFee (by linarith only [(F₀.pinned rₛ).large] : 1 ≤ A) hA hu)
    rw [mul_right_comm _ H,←Real.exp_add,show (c+10)*A + -((c+11)*A) = -A by ring]
  · filter_upwards [h₄,ae_restrict_of_ae hy,ae_restrict_of_ae hx.measured.ae_eq_mk]
      with z hz hz' hmk
    intro x h₅
    by_cases h : z ∈ E
    · refine (hz' x).trans ((le_abs_self _).trans ?_)
      refine (le_of_eq ?_).trans (le_add_of_nonneg_left (h₁ z x))
      unfold G
      rw [←hmk,indicator_of_mem h,Real.norm_eq_abs]
    exact (d.shapeSensorChange hk hi X ht z x).trans <| (hz x ⟨h₅,h⟩).trans (le_add_of_nonneg_right (hn _))


end Board
end Gauge
end Critical.Shield.Method.Vary
end
