import PaperAlignment.CommonPhiPointPaper

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiFrozenWindowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}


open Method Alarm
open Tangent.Match Lifts
namespace FrozenMatrix
variable {Q : ℝ} {M' : KineticMatrix}

local notation "Args" => (ℝ × State) × MatrixData
variable {c : ℝ} {M D : KineticMatrix}

variable {A Cₘ x₀ : ℝ} {N : ℕ} {a' : Gauge W φ m B N}

/-- The full working range. In particular there is no factor 1/2 in nearG. -/
structure FullWindow (n : ℕ) (Cₘ x₀ L c Q : ℝ) (M D : KineticMatrix) : Prop where
  length : L ∈ Set.Icc (n:ℝ) (n+1:ℝ)
  positive : 0 < Q
  pair : Working.Pair n M D
  mass : |c-1| < Cₘ*Q*Real.exp (2*L)
  clock : |Working.offset L Q D| ≤ x₀

theorem Window.full (h : Window N Cₘ x₀ L c Q M D) (hx : 0 < x₀) :
    FullWindow N Cₘ x₀ L c Q M D :=
  ⟨h.length,h.positive,h.pair,h.mass,h.clock.trans (by linarith only [hx])⟩

def StrictCap (a : Gauge W φ m B n) (A : ℝ) (hL : 0 < L) (hQ : 0 < Q) (c : ℝ)
    (M D : KineticMatrix) : Prop :=
  let i := cutoff hL hQ
  ∀ p : AnchorSite a i (center i c M) D,
    ∀ (j : ℕ) (hj : j ≤ a.grid.k) (u : a.grid.arc j), u.val ≤ -(n/100) →
      |(p.interior.phiPlane p.lower p.upper p.matrix).capValue hj u| < A*Q

theorem Cap.strict {hL : 0 < L} {hQ : 0 < Q} (h : Cap a A hL hQ c M D) (hA : 0 < A) :
    StrictCap a A hL hQ c M D := by
  intro p j hj u hu
  exact (h p j hj u hu).trans_lt (mul_lt_mul_of_pos_right (by linarith only [hA]) hQ)

theorem strict_iff_margin {hL : 0 < L} {hQ : 0 < Q}
    (p : AnchorSite a (cutoff hL hQ) (center (cutoff hL hQ) c M) D) :
    StrictCap a A hL hQ c M D ↔
      ∃ η > 0, ∀ (j : ℕ) (hj : j ≤ a.grid.k) (u : a.grid.arc j), u.val ≤ -(n/100) →
      |(p.interior.phiPlane p.lower p.upper p.matrix).capValue hj u| ≤ (A-η)*Q := by
  have he := (p.strict_cap_iff A).symm.trans (p.strict_cap_margin A)
  have heq : (center (cutoff hL hQ) c M).2.1^2 = Q := by
    change (coupling (cutoff hL hQ).strength (cutoff hL hQ).ε)^2 = Q
    rw [coupling_eq,Real.sq_sqrt hQ.le]
  rw [heq] at he
  exact ⟨fun h => he.mp (h p),fun h _ => he.mpr h⟩

end FrozenMatrix
end Critical.Shield.Prescribed
