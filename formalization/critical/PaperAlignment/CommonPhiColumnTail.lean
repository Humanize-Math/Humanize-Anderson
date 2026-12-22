import PaperAlignment.CommonPhiColumnAverages
import PaperAlignment.CommonPhiColumnRemove
import PaperAlignment.CommonPhiDelayedRaw
import PaperAlignment.CommonPhiCoupledMoment

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiColumnTailFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable [Nonempty Ω]
  {p d r u : ℕ}

/-- No heat parameter, kinetic differential or perturbed test appears
in these estimates. The vector is fixed before sampling. -/
def LiftAt (k : ℕ) (D J : ℝ) (f : RareWeakPDETest) (u p : ℕ) (η : ℝ) : Prop :=
  ∀ j < k, ∀ hj : j < a.grid.k, ∀ i : Fin (a.grid.tiles j).n, u+1 ≤ j →
    let b := j-(u+1)
    let hb := (Nat.sub_le j (u+1)).trans_lt hj
    let S := restore W ⁻¹' h.safe b
    (P₀).real Sᶜ ≤ Real.exp (-(D+2)*n) →
      h.RawBounds hb (h.testLift j i f) p (J*‖f.asLp‖^2) η

theorem lift_delay (hp : 0 < p) (hpn : (p:ℝ) = n) (hu : d ≤ u) (hf : 0 ≤ factor m J)
    (ht : ∀ b : Window, (M:ℝ) ≤ b.L → b.t ≤ 1 →
      ∃ V : UnitTorusDomain, (V:UnitTorusL2) = b.view.adjoint (l.probe r).asLp ∧
        b.t * ‖bareDomainOperator 1 V‖ ≤ TestingScale.energy (l.probe r))
    (hM : (M:ℝ)/β ≤ n)
    (hε : removeError q α (l.probe r) u ≤ delayTolerance D (factor m J) d / 2)
    (hR : h.LiftAt k D J (l.probe r) u p (delayTolerance D (factor m J) d / 2)) :
    h.DelayTail k D J ha l r d {u} := by
  intro j hj hj' i hh S hs
  have hu' := hh u (Finset.mem_singleton_self _)
  let b := j-(u+1)
  have hb : b < a.grid.k := (Nat.sub_le _ _).trans_lt hj'
  let T := restore W ⁻¹' h.safe b
  have hST : S ⊆ T := Set.preimage_mono (h.safe_antitone
    (Nat.sub_le_sub_left (Nat.add_le_add_right hu 1) j))
  have h₀ := hR j hj hj' i hu' ((measureReal_mono (compl_subset_compl.mpr hST)).trans hs)
  let z₀ := Classical.arbitrary (Space Ω)
  let v := h.testLift j i (l.probe r)
  have hv := ht _ (h.period hj' z₀ i hM) (grid_subunit hj')
  let x := h.heatProbe ha l hj' i r u z₀
  let Y := Alarm.diagonal (α₀) (h.stage b).ref (a.grid.t (b+1)) x
  let η := delayTolerance D (factor m J) d / 2
  have hη : 0 ≤ η := (half_pos (delayTolerance_pos D hf d)).le
  have hE : eLpNorm (fun _ : ℕ → Ω => η) p ((P₀).restrict T) ≤ ENNReal.ofReal η := by
    refine (eLpNorm_mono_measure _ (Measure.restrict_le_self)).trans ?_
    rw [eLpNorm_const _ (by exact_mod_cast hp.ne') (NeZero.ne (P₀)),
      measure_univ, ENNReal.one_rpow, mul_one, ← ofReal_norm_eq_enorm, Real.norm_of_nonneg hη]
  obtain ⟨he,hg⟩ := h.raw_bounds hb h₀
  have hh := he.coupled_tail
    (F:=energyColumn (a.grid.t (b+1)) x Y ∘ h.inverseAt hb)
    (G:=sizeColumn Y ∘ h.inverseAt hb) hp hf (h.drift_measurable hb v)
    (h.size_measurable hb ((a.grid.t (b+1))⁻¹ • v)) measurable_const
    (h.column_measured hj' ha J l i r u) hg hE
    (fun z => (h.remove_column hj' ha l r u hu' i hv z).trans hε)
  rw [hpn] at hh
  refine (measureReal_mono ?_).trans hh
  intro z hz
  exact ⟨hST hz.1,hz.2 u (Finset.mem_singleton_self _)⟩

end PhiPlane
end Critical.Shield.Prescribed
