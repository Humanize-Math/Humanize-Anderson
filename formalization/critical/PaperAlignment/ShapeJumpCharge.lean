import PaperAlignment.ShapeJumpCube
import Critical.AnnulusFreeJumpPrice
import PaperAlignment.ShapeSolveJumpStrong

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpChargeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance shapeJumpChargeSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpChargeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}


attribute [local instance] Room.dual
local notation "d₀" => shapeSensor d.room d.fit d.small (upperValue d)
open Tangent.Match.ShapeSolve
local notation "μ₁" => d.pointLaw (j+1)

theorem shapeDiscount (hN : 1 ≤ N) (hh : 0 ≤ H) :
    jumpLimit N H ≤ Sensor.reserve N (N^(-1/10:ℝ)*H) ∧
    Sensor.reserve N (N^(-1/10:ℝ)*H) ≤ N^(-1/5:ℝ)*H/2 ∧
    Sensor.reserve N (N^(-1/10:ℝ)*H) ≤ Sensor.reserve N H := by
  have hp := zero_lt_one.trans_le hN
  unfold Sensor.reserve jumpLimit
  rw [←Real.rpow_add hp,←mul_assoc _ (N^(-1/10:ℝ)),←Real.rpow_add hp,←Real.rpow_neg_one]
  refine ⟨?_,?_,?_⟩
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hN (by norm_num)) hh) (by norm_num)
  · refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN
        (by norm_num : (1/5000:ℝ)+ -1/8+ -1/10 ≤ -1/5)) hh) (by norm_num : (0:ℝ) ≤ 8)).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hN (by norm_num)) hh) (by norm_num)

def shapeScreen (hj : j < endIndex) (X : TangentV) (l : ℕ) (H : ℝ) :=
  ∃ F : (ℕ → Ω) → UnitTorus → ℝ, Measurable (Function.uncurry F) ∧
    (∀ z x,0 ≤ F z x) ∧ (∀ z,∃ b : ℝ, ∀ x,F z x ≤ b) ∧
    (∀ x, Even.Bound (μ₁) 128 (fun z => F z x) (2*((A^32)⁻¹*H))) ∧
    ∀ᵐ z ∂(μ₁), ∀ (x y : UnitTorus),
      (h₀).mask l z x ≠ 0 → dist y x ≤ Real.sqrt ((F₀.pinned rₛ).grid.t (l+1)) →
      ‖(h₀).vectorRate l z (arcDirectionAt (r₀) w.2.1.2.1 X) (integratedPath d hj X z l) y‖ ≤ F z y

theorem shapeLocalMask (hj : j < endIndex) (hl : l < level (F₀.pinned rₛ) N θ (j+1))
    (hr : d.shapeScreen hj X l H) (x : UnitTorus) :
    ∃ Y : (ℕ → Ω) → ℝ, (∀ z, 0 ≤ Y z) ∧
      Even.Bound (μ₁) 128 Y (fluctuation m A*(2*((A^32)⁻¹*H))) ∧
      ∀ z a, dist a x ≤ A^4 * Real.sqrt ((F₀.pinned rₛ).grid.t (l+1)) →
        |(h₀).maskRate l z (arcDirectionAt (r₀) w.2.1.2.1 X) (integratedPath d hj X z l) a| ≤ Y z := by
  obtain ⟨F,hF,h₁,h₂,h₃,h₄⟩ := hr
  let V (z) := integratedPath d hj X z l
  have ht := hl.trans_le ((F₀.pinned rₛ).scheduled d.fit d.small hj).bound
  have hn := (h₃ x).pos
  have hu : ∀ᵐ z ∂(μ₁), ∀ a, dist a x ≤ A^4 * Real.sqrt ((F₀.pinned rₛ).grid.t (l+1)) →
      (h₀).mask l z a ≠ 0 → ∀ y, dist y a ≤ Real.sqrt ((F₀.pinned rₛ).grid.t (l+1)) →
      ‖(h₀).vectorRate l z (arcDirectionAt (r₀) w.2.1.2.1 X) (V z) y‖ ≤ F z y := by
    filter_upwards [h₄] with z hz
    exact fun a _ h y hy => hz _ _ h hy
  obtain ⟨Y,hY,hme,hmom,hy⟩ := (h₀).mask_local_moment ht (arcDirectionAt (r₀) w.2.1.2.1 X) V
    (E:=(h₀).safe (level (F₀.pinned rₛ) N θ (j+1))) (by decide : 0 < 128) hn (by positivity : 0 ≤ A^4)
    F hF h₁ h₂ (fun y => (h₃ y).upper) x hu
  exact ⟨Y,hY,⟨mul_nonneg (fluctuation_nn _ _) hn,hme,hmom⟩,hy⟩

theorem shapeLocalPaid (hj : j < endIndex) (hr : Regime C N θ)
    (hh₀ : 0 ≤ H) (he : credit m * (16 * coefficient β) ≤ A)
    (hu : ∀ l ∈ between (F₀.pinned rₛ) N θ j, d.shapeScreen hj X l H) :
    LocalBill d hj X (N^(-1/10:ℝ)*H) := by
  intro x
  unfold localMajorant ShapeGauges.localPrice
  rw [d.shapeLaw (show j+1 ≤ endIndex from hj),shape_site d (show j+1 ≤ endIndex from hj)]
  let a := d.site (j:=j+1) hj
  let t := between (F₀.pinned rₛ) N θ j
  have hm' := fun l (hl : l ∈ t) => d.shapeLocalMask hj (Finset.mem_Ico.mp hl).2 (hu l hl) x
  choose! Y hY hmom hY' using hm'
  refine ⟨fun z i => Y i z,.of_forall fun z l hl => ⟨hY l hl z,?_⟩,?_⟩
  · intro y hy _
    refine hY' _ hl _ _ (hy.trans ?_)
    have ht := (Real.sqrt_pos.mpr ((F₀.pinned rₛ).grid.pos (l+1))).le
    have hx : A^2*A+1/10 ≤ A^4 := by
      have h₀' : 2 ≤ A := by linarith only [(F₀.pinned rₛ).large]
      have h₁ := one_le_pow₀ (n:=3) (by linarith only [h₀'] : 1 ≤ A)
      linarith only [h₁,mul_le_mul_of_nonneg_right h₀' (by linarith only [h₁] : 0 ≤ A^3)]
    refine (add_le_add (mul_le_mul_of_nonneg_left (d.between_radius hr hj hl) (sq_nonneg _))
      le_rfl).trans ?_
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hx ht)
  let V (l : ℕ) := a.S * Shot.priceAt (F₀.pinned rₛ) l
  have h₀' := fluctuation_nn m A
  have hM := q.setup.nonneg
  have hp' := a.positive
  let T (l : ℕ) z := V l * Y l z
  have ht (l) (hl : l ∈ t) : Even.Bound (d.pointLaw (j+1)) 128 (T l)
      (q.setup.M*A^2*(fluctuation m A*(2*((A^32)⁻¹*H)))) := by
    have hp₁ := (F₀.pinned rₛ).grid.pos (l+1)
    have hv : 0 ≤ V l := by unfold V Shot.priceAt; positivity
    have hz := (hmom l hl).scale (V l)
    rw [Real.norm_of_nonneg hv] at hz
    refine hz.mono ?_
    exact mul_le_mul_of_nonneg_right (d.between_cost hr hj hl) (by positivity)
  have hh' := (Even.Bound.uniform_sum (by decide) t ht).mono
    ((mul_le_mul_of_nonneg_right (d.between_card hj) (by positivity)).trans
      ((jump_credit m hh₀ hr.ready.large d.fit.low he).trans
        (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (shapeDiscount hr.ready.large hh₀).1
          (by norm_num)) (coefficient_pos q.beta).le)))
  convert hh'.capped using 1
  funext z
  simp only [Room.payment,Finset.mul_sum,V,T,a,t,between,mul_assoc]
  rfl


end Board
end Gauge
end Critical.Shield.Method.Vary
end
