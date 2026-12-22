import PaperAlignment.CommonPhiFrozenWindow

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace ContDiff
local instance commonPhiFrozenMassFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {A Cₘ x₀ θ E C J α : ℝ} {N b d : ℕ}

def OuterLocalization (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (N : ℕ) (Cₘ x₀ : ℝ) (F : C(UnitTorus, ℝ)) (δ : ℝ) : Prop :=
  ∀ L ∈ Set.Icc (N:ℝ) (N+1:ℝ), ∀ Q : ℝ, 0 < Q →
  ∀ M D, Working.Pair N M D → |Working.offset L Q D| ≤ x₀ →
  ∃ hG : matrixCube M (1/8), ∀ c : ℝ,
    (∃ R : Ω → UnitTorusOperator, ∀ᵐ z ∂(P : Measure Ω),
      IsDomainInverse (bare W φ L c Q M hG z) (R z)) ∧
    ∀ R : Ω → UnitTorusOperator,
      (∀ᵐ z ∂(P : Measure Ω), IsDomainInverse (bare W φ L c Q M hG z) (R z)) →
      δ ≤ 1 - Trajectory.FirstContact.M P (realEntry R (Outer.testVector F)) →
      |c-1| < Cₘ*Q*Real.exp (2*L)/2 ∧ |c| ≤ 2*Real.exp (2*L) ∧
      FullWindow N Cₘ x₀ L c Q M D

variable [StandardBorelSpace Ω] [Nonempty Ω]
theorem frozen_mass (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) :
    ∀ᶠ Cₘ : ℝ in atTop, ∀ F : C(UnitTorus, ℝ),
      ContDiff ℝ 16 (fun x : Coordinates 4 => F (torusProjection4 1 x)) →
      ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ x₀ : ℝ, x₀ ≤ 1/4 →
        OuterLocalization W φ n Cₘ x₀ F δ := by
  obtain ⟨C,hC,h⟩ := outer_mass W φ
  filter_upwards [eventually_ge_atTop C] with Cₘ hₘ
  intro F hf δ hδ
  filter_upwards [h F hf δ hδ] with n hn
  intro x₀ hx L hl Q hq M D hp hd
  obtain ⟨hG,hh⟩ := hn L hl Q hq D hp.reference
    (by rw [clock_offset]; exact hd.trans hx) M hp.symm hp.near
  refine ⟨hG,?_⟩
  intro c
  obtain ⟨hr,he⟩ := hh c
  refine ⟨hr,?_⟩
  intro R hR hdelta
  obtain ⟨hm,hc⟩ := he R hR hdelta
  have hm' : |c-1| < Cₘ*Q*Real.exp (2*L)/2 :=
    hm.trans_le (by gcongr)
  refine ⟨hm',hc,hl,hq,hp,?_,hd⟩
  linarith only [hm',abs_nonneg (c-1)]

end FrozenMatrix
end Critical.Shield.Prescribed
