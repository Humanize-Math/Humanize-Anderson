import PaperAlignment.CommonPhiContactFirst
import PaperAlignment.CommonPhiQuietWindow

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiContactPaperFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {A Cₘ x₀ : ℝ} [StandardBorelSpace Ω] [Nonempty Ω]

/-- From a nonzero bare response to the paper's half mass box, a
strictly interior prefix, and the precise list of possible first contacts
on the remaining arcs. This does not exclude contacts on the later arcs. -/
theorem contact_paper (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hβ : β ≤ 1/100)
    (hH : 4 ≤ m.H) (hδ : 6*(10*q.setup.δ) ≤ 1/4) (hx : x₀ ≤ 1/4) :
    ∀ᶠ Cₘ : ℝ in atTop, ∀ᶠ A : ℝ in atTop, ∀ F : C(UnitTorus, ℝ),
      ContDiff ℝ 16 (fun x : Coordinates 4 => F (torusProjection4 1 x)) →
    ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ B : ℝ, 1 ≤ B →
    ∀ b : Bank, let m := {m with probes := b.tests}
    ∀ a : Gauge W φ m B n,
    ∀ L ∈ Set.Icc (n:ℝ) (n+1:ℝ), ∀ Q : ℝ, ∀ hQ : 0 < Q,
    ∀ M D, Working.Pair n M D → |Working.offset L Q D| ≤ x₀ →
    ∃ hG : matrixCube M (1/8), ∀ c : ℝ,
      (∃ R : Ω → UnitTorusOperator, ∀ᵐ z ∂(P : Measure Ω),
        IsDomainInverse (bare W φ L c Q M hG z) (R z)) ∧
      ∀ R : Ω → UnitTorusOperator,
        (∀ᵐ z ∂(P : Measure Ω), IsDomainInverse (bare W φ L c Q M hG z) (R z)) →
        δ ≤ 1 - Trajectory.FirstContact.M P (realEntry R (Outer.testVector F)) →
        |c-1| < Cₘ*Q*Real.exp (2*L)/2 ∧
        ∃ h : FullWindow n Cₘ x₀ L c Q M D,
        let i := cutoff (a.pos.trans_le h.length.1) hQ
        ∃ p : AnchorSite a i (center i c M) D,
        let r := p.interior.phiPlane p.lower p.upper p.matrix
        (∀ (j : ℕ) (hj : j ≤ a.grid.k), a.grid.t j ≤ 2*a.startTime →
          ∀ v : a.grid.arc j, |r.capValue hj v| < A*Q/100) ∧
        ((∀ (j : ℕ) (hj : j ≤ a.grid.k) (u : a.grid.arc j),
          u.val ≤ -((n:ℝ)/100) → |r.capValue hj u| < A*Q/100) ∨
          ∃ (j : ℕ) (hj : j < a.grid.k) (u : a.grid.arc (j+1)),
          2*a.startTime < a.grid.t (j+1) ∧ r.FirstCross (A*Q/100) j hj u) := by
  filter_upwards [frozen_mass W φ,eventually_gt_atTop (0:ℝ)] with Cₘ hm hC
  filter_upwards [quiet_window W φ m hβ hH hδ hC hx] with A hA
  intro F hf δ hδ'
  filter_upwards [hm F hf δ hδ',hA] with n hn hquiet
  intro B hB b m' a L hL Q hQ M D hpair hc
  obtain ⟨hG,hm'⟩ := hn x₀ hx L hL Q hQ M D hpair hc
  refine ⟨hG,fun c => ⟨(hm' c).1,?_⟩⟩
  intro R hR hnonzero
  obtain ⟨hhalf,_,h⟩ := (hm' c).2 R hR hnonzero
  obtain ⟨p,hp⟩ := hquiet B hB b a L c Q M D h
  refine ⟨hhalf,h,p,hp,?_⟩
  by_cases hh : ∀ (j : ℕ) (hj : j ≤ a.grid.k) (u : a.grid.arc j), u.val ≤ -((n:ℝ)/100) →
      |(p.interior.phiPlane p.lower p.upper p.matrix).capValue hj u| < A*Q/100
  · exact Or.inl hh
  push_neg at hh
  have ht : a.grid.t 0 ≤ 2*a.startTime :=
    a.grid.start.trans_le (le_mul_of_one_le_left a.startTime_pos.le (by norm_num))
  obtain ⟨j,hj,u,hu⟩ := (p.interior.phiPlane p.lower p.upper p.matrix).first_cross
    (hp 0 (Nat.zero_le _) ht) hh
  exact Or.inr ⟨j,hj,u,lt_of_not_ge (fun hs => not_le_of_gt (hp _ hj hs u) hu.hit),hu⟩

#print axioms contact_paper
end FrozenMatrix
end Critical.Shield.Prescribed
