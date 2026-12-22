import PaperAlignment.CommonPhiMoveRate
import PaperAlignment.CommonPhiZeroLimit

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiMoveBoundsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable [Nonempty Ω] {η C ε : ℝ} {p u : ℕ} {f : RareWeakPDETest}

/-- Absolute first moment at zero is already controlled by the cap. -/
def ModesAt (k : ℕ) (D J η C : ℝ) : Prop :=
  ∀ b < k, ∀ hb : b < a.grid.k,
    let S := restore W ⁻¹' h.safe b
    (P₀).real Sᶜ ≤ Real.exp (-(D+2)*n) → h.ModeBounds hb J η C

def VariationAt (k : ℕ) (D : ℝ) (f : RareWeakPDETest) (u p : ℕ) (ε : ℝ) : Prop :=
  ∀ j < k, ∀ hj : j < a.grid.k, ∀ i : Fin (a.grid.tiles j).n, u+1 ≤ j →
    let b := j-(u+1)
    let hb := (Nat.sub_le j (u+1)).trans_lt hj
    let S := restore W ⁻¹' h.safe b
    let v := h.testLift j i f
    (P₀).real Sᶜ ≤ Real.exp (-(D+2)*n) →
      eLpNorm (h.firstVariation hb v) p ((P₀).restrict S) ≤ ENNReal.ofReal ε ∧
      eLpNorm (h.secondVariation hb v) p ((P₀).restrict S) ≤ ENNReal.ofReal ε

theorem modePrice_le {t Q : ℝ} {V : UnitTorusDomain} (hη : 0 < η) (hC : 0 ≤ C)
    (ht : 0 < t) (hn : ‖(V:UnitTorusL2)‖ ≤ ‖f.asLp‖)
    (he : t * ‖bareDomainOperator 1 V‖ ≤ Q) :
    modePrice t η C V ≤ η * ‖f.asLp‖^2 + C * ‖f.asLp‖ * Q := by
  exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) hη.le)
    (mul_le_mul (mul_le_mul_of_nonneg_left hn hC) he (by positivity) (by positivity))

variable [StandardBorelSpace Ω]
theorem modes_spectral (hm : MovingProbes m) (hJ : 0 ≤ J) (hη : 0 < η) (hC : 0 ≤ C)
    (ht : ∀ b : Window, (M:ℝ) ≤ b.L → b.t ≤ 1 →
      ∃ V : UnitTorusDomain, (V:UnitTorusL2) = b.view.adjoint f.asLp ∧
        b.t * ‖bareDomainOperator 1 V‖ ≤ TestingScale.energy f)
    (hN : (M:ℝ)/β ≤ n)
    (hε : 2*η*‖f.asLp‖^2 + C*‖f.asLp‖ * (TestingScale.energy f/(1+q.setup.g)^u) ≤ ε)
    (hM : h.ModesAt k D J η C) (hV : h.VariationAt k D f u p ε) :
    h.SpectralAt k D J f u p ε := by
  intro j hj hj' i hu b hb S hs
  have hh := hM b ((Nat.sub_le _ _).trans_lt hj) hb hs
  refine ⟨?_,?_,hV j hj hj' i hu hs⟩ <;>
    let z₀ := Classical.arbitrary (Space Ω)
  all_goals
    obtain ⟨V,hv,he⟩ := ht _ (h.period hj' z₀ i hN) (grid_subunit hj')
    change (V:UnitTorusL2) = h.testLift j i f at hv
    have hn : ‖(V:UnitTorusL2)‖ ≤ ‖f.asLp‖ := by
      rw [hv]
      exact (h.testWindow j i z₀).lift_norm _
    have hg := h.delayed_graph hj' z₀ i u hu V he
    have hp := modePrice_le hη hC (a.grid.pos (b+1)) hn hg
    obtain ⟨ha,hb'⟩ := h.mode_entry hb hm hη hC hh V
    rw [←hv]
  · linarith only [ha,hp,hε,mul_nonneg hη.le (sq_nonneg ‖f.asLp‖)]
  · have hl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2)
      (add_nonneg hJ hη.le)
    linarith only [hb',hp,hε,hl]

end PhiPlane
end Critical.Shield.Prescribed
