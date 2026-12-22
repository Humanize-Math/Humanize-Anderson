import PaperAlignment.CommonPhiRefSite

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiRefReadyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent VaryMatrix
open scoped ContinuousMap
open Lifts (MatrixData)
namespace AnchorSite
local notation "Args" => (ℝ × State) × MatrixData
variable {i : Cutoff} {r : MatrixData} (p : AnchorSite a i x (G (0,0,r))) (hr : ‖r‖ < 1/8)

include hr in
theorem moving_core (A x₀ : ℝ) (h : x.2.1 = coupling i.strength i.ε) :
    (parameters i x,r) ∈ MovingCap.physical a A x₀ ↔
      (p.peakCap ≤ 3*A/4*x.2.1^2 ∧ |i.y * Real.sqrt (G (0,0,r)).det/i.length-1| ≤ 3*x₀/4) ∧
        ∀ k l, |G x k l - G (0,0,r) k l| ≤ (n^4)⁻¹/2 := by
  have he : (parameters i x,r) ∈ MovingCap.physical a A x₀ ↔
      p.moving hr ∈ MovingCap.core A x₀ := by
    constructor
    · rintro ⟨v,hv,he⟩
      have hh : v = p.moving hr := Subtype.ext he
      exact hh ▸ hv
    exact fun hv => ⟨p.moving hr,hv,rfl⟩
  rw [he]
  simp only [MovingCap.core,Set.mem_inter_iff,Set.mem_setOf_eq,p.moving_closed,
    p.moving_ratio hr h,p.moving_separation]

include hr in
theorem moving_room (A x₀ : ℝ) (h : x.2.1 = coupling i.strength i.ε) :
    (parameters i x,r) ∈ MovingCap.expanded a A x₀ ↔
      (p.peakCap < A*x.2.1^2 ∧ |i.y * Real.sqrt (G (0,0,r)).det/i.length-1| < x₀) ∧
        ∀ k l, |G x k l - G (0,0,r) k l| < (n^4)⁻¹ := by
  have he : (parameters i x,r) ∈ MovingCap.expanded a A x₀ ↔
      p.moving hr ∈ MovingCap.room A x₀ := by
    constructor
    · rintro ⟨v,hv,he⟩
      have hh : v = p.moving hr := Subtype.ext he
      exact hh ▸ hv
    exact fun hv => ⟨p.moving hr,hv,rfl⟩
  rw [he]
  simp only [MovingCap.room,Set.mem_inter_iff,Set.mem_setOf_eq,p.moving_open,
    p.moving_ratio hr h,p.moving_separation]

def coordinates (Gₐ : KineticMatrix) : MatrixData :=
  let e := Fintype.equivFinOfCardEq (by decide : Fintype.card Record.Upper = 10)
  fun k => Gₐ (e.symm k).val.1 (e.symm k).val.2 -
    (1:KineticMatrix) (e.symm k).val.1 (e.symm k).val.2

theorem coordinates_small (h : matrixCube Gₐ (1/128)) : ‖coordinates Gₐ‖ < 1/8 := by
  refine lt_of_le_of_lt ?_ (by norm_num : (1:ℝ)/128 < 1/8)
  rw [pi_norm_le_iff_of_nonempty]
  intro k
  rw [Real.norm_eq_abs]
  exact h _ _

theorem coordinates_physical {Gₐ : KineticMatrix} (u : AnchorSite a i x Gₐ)
    (hG : matrixCube Gₐ (1/128)) (hsym : ∀ l k, Gₐ l k = Gₐ k l)
    (h : x.2.1 = coupling i.strength i.ε) (A x₀ : ℝ) :
    let z := (parameters i x,coordinates Gₐ)
    z ∈ MovingCap.admissible a ∧
    (z ∈ MovingCap.physical a A x₀ ↔
      (u.peakCap ≤ 3*A/4*x.2.1^2 ∧ |i.y * Real.sqrt Gₐ.det/i.length-1| ≤ 3*x₀/4) ∧
        ∀ k l, |G x k l - Gₐ k l| ≤ (n^4)⁻¹/2) ∧
    (z ∈ MovingCap.expanded a A x₀ ↔
      (u.peakCap < A*x.2.1^2 ∧ |i.y * Real.sqrt Gₐ.det/i.length-1| < x₀) ∧
        ∀ k l, |G x k l - Gₐ k l| < (n^4)⁻¹) := by
  have ht := coordinates_small hG
  have he : G (0,0,coordinates Gₐ) = Gₐ :=
    center_matrix (i:=i) (c:=0) hsym
  generalize coordinates Gₐ = r at ht he ⊢
  subst Gₐ
  exact ⟨u.moving_interior ht,u.moving_core ht A x₀ h,u.moving_room ht A x₀ h⟩

end AnchorSite
end Critical.Shield.Prescribed
