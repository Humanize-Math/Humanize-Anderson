import PaperAlignment.CommonPhiContactJump
import PaperAlignment.CommonPhiContactCurve

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiContactFirstFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Alarm Selection
open scoped ComplexConjugate
namespace PhiPlane
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j < a.grid.k) (z : Space Ω)
local notation "τ" => a.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

variable {α J D : ℝ} {M k : ℕ} {ha : 0 < α} {l : Direct.List} {E : ℕ → ℕ → ℝ}

open Gauge.Shot (channel)
variable {κ C η : ℝ}



open Micro
local notation "f₀" => Mass.unitVector

/-- The order on faces is lexicographic in the arc number and radius.
The full preceding arcs are strictly inside the cap. A discontinuous
crossing can occur only on a post-insertion face, with negative sign. -/
structure FirstCross (T : ℝ) (j : ℕ) (hj : j < a.grid.k) (u : a.grid.arc (j+1)) : Prop where
  stop : u.val ≤ -(n/100)
  before : ∀ i ≤ j, ∀ (hi : i ≤ a.grid.k) (v : a.grid.arc i), |h.capValue hi v| < T
  earlier : ∀ v : a.grid.arc (j+1), v.val < u.val → |h.capValue hj v| < T
  hit : T ≤ |h.capValue hj u|
  alternative : |h.capValue hj u| = T ∨
    (u = arcStart a (j+1) ∧ h.capValue hj u ≤ -T)

theorem first_cross {T : ℝ} (h₀ : ∀ v : a.grid.arc 0, |h.capValue (Nat.zero_le _) v| < T)
    (hex : ∃ (i : ℕ) (hi : i ≤ a.grid.k) (u : a.grid.arc i),
      u.val ≤ -(n/100) ∧ T ≤ |h.capValue hi u|) :
    ∃ (j : ℕ) (hj : j < a.grid.k) (u : a.grid.arc (j+1)), h.FirstCross T j hj u := by
  classical
  have he := Nat.find_spec hex
  have hp : ∀ i < Nat.find hex, ¬∃ (hi : i ≤ a.grid.k) (u : a.grid.arc i),
      u.val ≤ -(n/100) ∧ T ≤ |h.capValue hi u| := fun _ hi => Nat.find_min hex hi
  generalize Nat.find hex = k at he hp
  rcases k with _|j
  · obtain ⟨_,u,_,hu⟩ := he
    exact False.elim (not_le_of_gt (h₀ u) hu)
  obtain ⟨hj,hj'⟩ := he
  obtain ⟨u,hu,hh,hl,hf⟩ := first_contact_curve (h.cap_continuous hj).abs hj'
  have hb (i : ℕ) (hi : i ≤ j) (hi' : i ≤ a.grid.k) (v : a.grid.arc i) :
      |h.capValue hi' v| < T := by
    have hv : v.val ≤ -(n/100) :=
      v.property.2.trans ((a.grid.logPoint_mono (Nat.succ_le_succ hi)).trans (u.property.1.trans hu))
    exact lt_of_not_ge fun hc => hp i (Nat.lt_succ_of_le hi) ⟨hi',v,hv,hc⟩
  refine ⟨j,hj,u,hu,hb,hl,hh,?_⟩
  rcases hf with he|he
  · exact Or.inl he
  have hu' : u = arcStart a (j+1) := Subtype.ext he
  refine Or.inr ⟨hu',?_⟩
  have hlt : h.capValue hj u < T := by
    rw [hu']
    exact (h.cap_insertion hj).trans_lt ((le_abs_self _).trans_lt
      (hb j le_rfl (Nat.le_of_succ_le hj) (arcEnd a j)))
  exact le_of_not_gt fun hv => not_le_of_gt (abs_lt.mpr ⟨hv,hlt⟩) hh

end PhiPlane
end Critical.Shield.Prescribed
