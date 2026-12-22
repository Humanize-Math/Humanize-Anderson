import PaperAlignment.ShapeJumpTwins
import Critical.TangentSlotPaid

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpInertFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 530000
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

local instance shapeJumpInertSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpInertBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

attribute [local instance] Room.dual
open scoped Classical
local notation "D₀" => Directions (endLevel+1)
variable {lo D : ℕ}


local notation "π₀" => coord (endLevel+1)
local notation "Dᵣ" => UnitTorusDomain
local notation "H₀" => UnitTorusL2
local notation "τ₀" => Real.sqrt (F₀.grid.t (i+1))
local notation "window₀" => A^4*(τ₀)
local notation "size₀" => A^3*(τ₀)
open Shot.Thermal
open Alarm.OffBall.Collar

open Shot
open Shot Room.RawMotion in
theorem shapeInertMeas (hk : k ≤ endIndex) (X : TangentV) (hi : i < (F₀.pinned rₛ).grid.k)
    (x : UnitTorus × UnitTorus) :
    AEStronglyMeasurable (frozenEntry (F₀.pinned rₛ) i 1 (d.shapeInert hk X hi) x)
      ((ν₀).restrict ((h₀).safe i)) := by
  let a := (h₀).frozenFace hi
  let v := passing w A (r₀) X
  have hb : StronglyMeasurable a.b.V := (h₀).frozenV_meas i
  have hg := green_meas a hb
  have hv := insertion_meas a hb v.2.1
  let hπ := (pause_le (F₀.pinned rₛ) N θ k i).trans hk
  have hm := (finite_inputJet (h₀) d.room hi.le (r₀) X).1
  have hu := (responseValue_mem d hπ X (motionRows d X (pause (F₀.pinned rₛ) N θ k i)) hi.le).1
  have ht : AEStronglyMeasurable (fun z => d.driftState hπ X z i)
      ((ν₀).restrict ((h₀).safe i)) :=
    (hm.add hu).const_smul (-(scaling w A (r₀) X)⁻¹)
  have hT : AEStronglyMeasurable (d.shapeInert hk X hi)
      ((ν₀).restrict ((h₀).safe i)) :=
    (hg.aestronglyMeasurable.mul
      (hv.aestronglyMeasurable.add (ht.mul hg.aestronglyMeasurable))).const_smul ((-(a.base^2)⁻¹:ℝ):ℂ)
  refine (frozenEntry_meas (σ:=1) (s:=F₀.pinned rₛ) (i:=i) hT.stronglyMeasurable_mk x).aestronglyMeasurable.congr ?_
  filter_upwards [hT.ae_eq_mk] with z hz
  unfold frozenEntry
  rw [←hz]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem shapeScaleKernel (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (b : ℝ)
    (v : State) (T : Op) (x y : UnitTorus) :
    slotKernel a z (b • v) (b • T) x y = ‖b‖ * slotKernel a z v T x y := by
  have he (f g : UnitTorusL2) :
      slotOutput a z (b • v) (b • T) f g = (b:ℂ)*slotOutput a z v T f g := by
    change ⟪a.G z f,kineticJet (b • v) (lift a z g) + (b • T) (a.G z g)⟫_ℂ =
      (b:ℂ)*⟪a.G z f, kineticJet v (lift a z g) + T (a.G z g)⟫_ℂ
    rw [Room.kinetic_scale,ContinuousLinearMap.smul_apply,←smul_add,←Complex.coe_smul,
      inner_smul_right]
  rw [slotKernel_eq, slotKernel_eq, he, norm_mul, Complex.norm_real]
  ring

theorem shapeInertScale (hk : k ≤ endIndex) (X : TangentV) (hi : i < (F₀.pinned rₛ).grid.k)
    (x : UnitTorus × UnitTorus) (z : ℕ → Ω) :
    frozenEntry (F₀.pinned rₛ) i 1 (d.shapeOld hk X hi) x z =
    scaling w A (r₀) X * frozenEntry (F₀.pinned rₛ) i 1 (d.shapeInert hk X hi) x z := by
  let c := scaling w A (r₀) X
  have hc : 0 < c := Shot.factor_pos A (r₀) w.2.1.2.1 X
  let v := passing w A (r₀) X
  let hi' := (pause_le (F₀.pinned rₛ) N θ k i).trans hk
  let a := (h₀).frozenFace hi
  have hv : (-c) • v = forward (r₀) w.2.1.2.1 X := by
    unfold v passing
    rw [smul_smul,neg_mul_neg,mul_inv_cancel₀ hc.ne',one_smul]
  have hu : (-c) • (d.driftState hi' X z i) = d.shapeState hi' X z i := by
    change (-c) • ((-c⁻¹) • totalMotion d hi' X i z) = _
    rw [smul_smul,neg_mul_neg,mul_inv_cancel₀ hc.ne',one_smul]
    rfl
  have hh {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (he : a = b) (T : Op) :
      a^3 * ‖physicalHeatSmoothedKernel (warm_pos ha) T x‖ =
      b^3 * ‖physicalHeatSmoothedKernel (warm_pos hb) T x‖ := by subst b; rfl
  rw [d.shapeInertEvaluation,frozenEntry,one_mul,hh ((F₀.pinned rₛ).grid.pos _) a.positive ((h₀).frozen_time hi).symm]
  change slotKernel a z (forward (r₀) w.2.1.2.1 X).2.1 (d.shapeState hi' X z i) x.1 x.2 = _
  rw [← hv,← hu]
  exact (shapeScaleKernel a z (-c) v.2.1 (d.driftState hi' X z i) x.1 x.2).trans
    (by rw [norm_neg,Real.norm_of_nonneg hc.le])

section
variable {S : Set (ℕ → Ω)} {b' L' E' t : ℝ}
theorem shapeInertBill
    (hk : k ≤ endIndex) (hi : i < (F₀.pinned rₛ).grid.k) (hw : w ∈ Plate β J A)
    (nh : (k : ℝ) ≤ A) (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (hφ : 2*(TwoLoop.Return.FinitePart.segment φ ψ rₛ.1 rₛ.2).radius ≤ A) (hm : m.d.φ.radius ≤ A) (ha : m.dependency ≤ A)
    {f : ℕ} (hf : 60 ≤ f) (ht : A^f*(F₀.pinned rₛ).grid.t (i+1) ≤ (F₀.pinned rₛ).grid.t (l+1))
    (hA : 32770 ≤ A) (hh : SlotSize ((h₀).frozenFace hi) (size₀) (Real.exp A^21) ε)
    (hc : 0 ≤ c) (h₁ : ShapeGauges.Move.Full d X 256 (σ₀) c)
    (h₂ : 2*(4096*(Real.exp A^21)^11*Real.sqrt ε)*Real.exp ((c+3)*A) +
      4*Real.exp ((c+220)*A)*Real.exp (-(4*(c+64)*A)) ≤ Real.exp (-15*A))
    (hS : MeasurableSet S) (he : S ⊆ (h₀).safe i)
    (hr : (ν₀).real Sᶜ ≤ Real.exp (-256*(4*(c+64)*A)))
    (hb : Real.exp ((c+220)*A) ≤ a₂)
    (x : UnitTorus × UnitTorus) (hT : 1 ≤ t)
    (h₃ : Capped ((ν₀).restrict S) 128 (frozenEntry (F₀.pinned rₛ) i 1 (d.shapeInert hk X hi) x) (t*a₁)) :
    Bill W (sensorRadius (F₀.pinned rₛ) l) a₁ a₂ (Real.exp (-15*A)) 1
      (fun z => t⁻¹*S.indicator (frozenEntry (F₀.pinned rₛ) i 1 (d.shapeInert hk X hi) x) z) := by
  let Y := frozenEntry (F₀.pinned rₛ) i 1 (d.shapeInert hk X hi) x
  let L := 4096*(Real.exp A^21)^11*Real.sqrt ε
  let U := (OffBall.rawInfo W (testing (sensorRadius (F₀.pinned rₛ) l) x.2)).le
  have h₄ := Twin.first ν₀ U
  have h₅ := Twin.second ν₀ U
  obtain ⟨V,hV,hv⟩ := d.drift_amplitude ((pause_le (F₀.pinned rₛ) N θ k i).trans hk) hi
    (by linarith only [hA]) hc h₁
  have hM : AEStronglyMeasurable Y ((ν₀).restrict S) :=
    (d.shapeInertMeas hk X hi x).mono_measure (Measure.restrict_mono he le_rfl)
  have hy : Bound ν₀ 256 (S.indicator Y) (Real.exp ((c+220)*A)) := by
    refine Bound.indicator ((hV.mono_measure Measure.restrict_le_self).weighted
      (by positivity : 0 ≤ 96*(Real.exp A^21)^10) hM ?_ |>.mono
      (slot_moment_loss (by linarith only [hA]))) hS
    filter_upwards [ae_restrict_of_ae hv] with z hz
    unfold Y
    rw [d.shapeInertEvaluation]
    exact (hh.absolute _ _ _ _ _).trans (mul_le_mul_of_nonneg_left hz (by positivity))
  have hc' : 0 ≤ L := by unfold L; positivity
  have hd' : ∀ᵐ z ∂Twin.law ν₀ U, z.1 ∈ S → z.2 ∈ S →
      ‖Y z.1-Y z.2‖ ≤ L*(‖V z.1‖+‖V z.2‖) := by
    filter_upwards [d.shapePausedEntry hk X hi hw nh hB hφ hm ha hf ht hA hh x,
      h₄.quasiMeasurePreserving.ae hv,h₅.quasiMeasurePreserving.ae hv] with z hz hu ho hp hq
    refine (hz (he hp) (he hq)).trans (mul_le_mul_of_nonneg_left ?_ hc')
    refine le_trans ?_ (add_le_add hu ho)
    linarith only [norm_nonneg (kinetic (v₀).2.1)]
  obtain ⟨hx₁,hx₂,hx₃⟩ := Twin.paid_cut h₄ h₅ hS hT hy hV hc' hr hd' h₃
  exact local_bill (W:=W) (x:=x.2) hx₁ (hx₂.mono hb) (hx₃.mono h₂)

end

end Board
end Gauge
end Critical.Shield.Method.Vary
end
