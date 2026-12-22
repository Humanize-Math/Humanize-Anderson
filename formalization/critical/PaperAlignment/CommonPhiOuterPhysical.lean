import PaperAlignment.CommonPhiOuterBox

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiOuterPhysicalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def bare (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (L c Q : ℝ) (G : KineticMatrix) (hG : matrixCube G (1/8))
    (z : Ω) : Hamiltonian :=
  (matrixKinetic G hG).D +
    (((c-1:ℝ):ℂ) • (1:UnitTorusOperator) -
      torusScaledNoiseOperator (Real.sqrt Q:ℂ) (φ.sample W (Real.exp (-L)) z)).toLinearMap.comp
      UnitTorusDomain.subtype

theorem bare_eq (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hL : 0 < L) (hQ : 0 < Q) (c : ℝ)
    (G : KineticMatrix) (hG : matrixCube G (1/8)) :
    matrixHamiltonian W φ (cutoff hL hQ) c G hG = bare W φ L c Q G hG := by
  funext z
  rw [matrixHamiltonian,fixedMassPerturbation,coupling_eq]
  rfl

variable [StandardBorelSpace Ω] [Nonempty Ω]
/-- The mass interval forced by one nonzero entry is uniform in the test,
threshold and both matrices. There is no mass restriction on the input. -/
theorem outer_mass (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) :
    ∃ Cₘ : ℝ, 0 < Cₘ ∧ ∀ F : C(UnitTorus, ℝ),
      ContDiff ℝ 16 (fun x : Coordinates 4 => F (torusProjection4 1 x)) →
      ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ L ∈ Set.Icc (n:ℝ) (n+1:ℝ), ∀ Q : ℝ, 0 < Q →
      ∀ Gₐ : KineticMatrix, matrixCube Gₐ (1/128) →
      |(coefficient Gₐ * L * Q)⁻¹ - 1| ≤ 1/4 →
      ∀ G : KineticMatrix, (∀ l k, G l k = G k l) →
      (∀ l k, |G l k - Gₐ l k| ≤ ((n:ℝ)^4)⁻¹) →
      ∃ hG : matrixCube G (1/8), ∀ c : ℝ,
      (∃ R : Ω → UnitTorusOperator, ∀ᵐ z ∂(P : Measure Ω),
        IsDomainInverse (bare W φ L c Q G hG z) (R z)) ∧
      ∀ R : Ω → UnitTorusOperator,
      (∀ᵐ z ∂(P : Measure Ω), IsDomainInverse (bare W φ L c Q G hG z) (R z)) →
      δ ≤ 1 - M P (realEntry R (Outer.testVector F)) →
        |c-1| < Cₘ*Q*Real.exp (2*L)/2 ∧ |c| ≤ 2*Real.exp (2*L) := by
  obtain ⟨C,hC,h⟩ := Method.T_anchor_mass W φ
  refine ⟨C,hC,?_⟩
  intro F hF δ hd
  filter_upwards [h F hF δ hd,eventually_ge_atTop (2:ℕ)] with n hn hn'
  intro L hL Q hQ Gₐ hₐ hx G hg hnear
  have hp : 0 < L := lt_of_lt_of_le (by exact_mod_cast (show 0 < n by omega)) hL.1
  have hG := anchor_cube hn' hₐ hnear
  refine ⟨hG,?_⟩
  intro c
  have he := hn (cutoff hp hQ) (by rwa [length_eq]) Gₐ hₐ (by rwa [clock_eq]) G hg hG c
  rw [bare_eq,mass_unit,length_eq] at he
  exact he

end FrozenMatrix
end Critical.Shield.Prescribed
