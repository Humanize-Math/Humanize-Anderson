import PaperAlignment.CommonPhiDetunePhysical
import PaperAlignment.CommonPhiFrozenMass

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiDetunePaperFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def contraction (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hL : 0 < L) (hQ : 0 < Q) (M : KineticMatrix)
    (hM : matrixCube M (1/8)) :=
  (Outer.physical φ W (cutoff hL hQ) M hM).contraction (P : Measure Ω)

variable [StandardBorelSpace Ω] [Nonempty Ω]

/-- Sharp localization at the outer edge, for every prescribed
fraction of q ε⁻². The center uses the physical matrix. -/
theorem detune_paper (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (F : C(UnitTorus, ℝ))
    (hF : ContDiff ℝ 16 (fun x : Coordinates 4 => F (torusProjection4 1 x)))
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ L ∈ Set.Icc (n:ℝ) (n+1:ℝ), ∀ Q : ℝ, ∀ hQ : 0 < Q,
      ∀ M D, Working.Pair n M D → |Working.offset L Q D| ≤ 1/4 →
      ∀ hM : matrixCube M (1/8), ∀ c : ℝ,
      (∃ R : Ω → UnitTorusOperator, ∀ᵐ z ∂(P : Measure Ω),
        IsDomainInverse (bare W φ L c Q M hM z) (R z)) ∧
      ∀ R : Ω → UnitTorusOperator,
      (∀ᵐ z ∂(P : Measure Ω), IsDomainInverse (bare W φ L c Q M hM z) (R z)) →
      δ ≤ 1 - Trajectory.FirstContact.M P (realEntry R (Outer.testVector F)) →
      ∀ hL : 0 < L, |c-1 - Q*contraction W φ hL hQ M hM| < η*Q*Real.exp (2*L) := by
  let r := max (1/η) 1
  have hr : 1 ≤ r := le_max_right _ _
  have hr' : 1/η ≤ r := le_max_left _ _
  filter_upwards [Method.T_anchor_detune W φ hr F hF δ hδ,eventually_ge_atTop (2:ℕ)] with n hn hn'
  intro L hL Q hQ M D hp hx hM c
  have hl : 0 < L := lt_of_lt_of_le (by exact_mod_cast (show 0 < n by omega)) hL.1
  have he := hn (cutoff hl hQ) (by rwa [length_eq]) D hp.reference
    (by rw [clock_eq,clock_offset]; exact hx) M hp.symm hM c
  rw [bare_eq,coupling_eq,Real.sq_sqrt hQ.le] at he
  refine ⟨he.1,?_⟩
  intro R hR hnonzero hL'
  refine (he.2 R hR hnonzero).trans_le ?_
  have hi : 1/(cutoff hl hQ).ε^2 = Real.exp (2*L) := by rw [Seed.inv_sq,length_eq]
  rw [show Q/(cutoff hl hQ).ε^2 = Q*(1/(cutoff hl hQ).ε^2) by ring,hi,div_le_iff₀ (zero_lt_one.trans_le hr)]
  have hh := (div_le_iff₀' hη).mp hr'
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ Q*Real.exp (2*L) by positivity)]

#print axioms detune_paper
end FrozenMatrix
end Critical.Shield.Prescribed
