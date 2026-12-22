import PaperAlignment.CommonPhiVaryTrack
import PaperAlignment.CommonPhiVaryField
import PaperAlignment.CommonPhiVaryMotion

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiVarySystemFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Tangent Alarm
open scoped ContDiff
open Lifts (MatrixData)
namespace MovingCap
local notation "Args" => (ℝ × State) × MatrixData
variable {C θ : ℝ} {j : ℕ} (hj : j ≤ a.grid.k) (hs : -s ∈ a.grid.arc j)

open scoped ENNReal

/-- A single field for any prescribed finite family. The reference is
a coordinate of the differential equation, hence the variation estimate
applies to full solutions of that equation on closed intervals. -/
def FieldOn (D : Finset UnitTorusL2) (K : Set Args) (θ C : ℝ) (d : ℕ) :=
  ∃ (g : Args → Args) (T : Set Args), ContDiff ℝ ∞ g ∧ IsCompact T ∧
    (∀ y ∉ T, g y = slope 0) ∧ (∀ y, g y ∈ SpeedLimit n (enlarged C)) ∧
    (∀ y ∈ K, g y ∈ Active hj hs ((n^d)⁻¹) D n θ (enlarged C) y) ∧
    ∀ {u w : ℝ} (γ : ℝ → Args), (∀ t ∈ Icc u w, γ t ∈ K) →
      (∀ t ∈ Icc u w, HasDerivWithinAt γ (g (γ t)) (Icc u w) t) →
      ∀ f ∈ D, eVariationOn (monitor hj hs ((n^d)⁻¹) f ∘ γ) (Icc u w) ≤
        ENNReal.ofReal (3*Real.exp (-n/10)*(w-u))

theorem field_on {K : Set Args} {E X : ℝ} {d : ℕ} (p : a.Account X)
    (hC : 0 ≤ C) (hK : IsCompact K) (hi : K ⊆ admissible a)
    (h : K ⊆ viable a C θ E d)
    (D : Finset UnitTorusL2) (hD : ∀ f ∈ D, ‖f‖ ≤ E)
    (hj : terminalFace a ≤ a.grid.k) (hs : -(n/100) ∈ a.grid.arc (terminalFace a)) :
    FieldOn hj hs D K θ C d := by
  obtain ⟨g,T,hg,hT,hb,hv,ha⟩ := smooth_on_viable hC hK h D hD hj hs
  refine ⟨g,T,hg,hT,hb,hv,ha,?_⟩
  intro u w γ hk hd f hf
  have hn := a.pos
  exact variation_on_orbit hj hs p (g:=g) (θ:=θ) (C:=enlarged C) (by positivity) hf
    (fun t ht => hi (hk t ht)) (fun t ht => ha _ (hk t ht))
    (fun _ _ => (hv _).2.1) hd

end MovingCap
end Critical.Shield.Prescribed
