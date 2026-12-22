import PaperAlignment.CommonPhiInitialIntegral

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiContactCurveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- Earliest time in an arc up to a possibly truncated right endpoint. -/
theorem first_contact_curve {l r stop T : ℝ} {f : Icc l r → ℝ} (hf : Continuous f)
    (hex : ∃ t : Icc l r, t.val ≤ stop ∧ T ≤ f t) :
    ∃ t : Icc l r, t.val ≤ stop ∧ T ≤ f t ∧
      (∀ s : Icc l r, s.val < t.val → f s < T) ∧ (f t = T ∨ t.val = l) := by
  letI : CompactSpace (Icc l r) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hc : IsClosed {t : Icc l r | t.val ≤ stop ∧ T ≤ f t} :=
    (isClosed_le continuous_subtype_val continuous_const).inter
      (isClosed_le continuous_const hf)
  obtain ⟨t,⟨hs,ht⟩,hmin⟩ := hc.isCompact.exists_isMinOn hex continuous_subtype_val.continuousOn
  have hprev (s : Icc l r) (hu : s.val < t.val) : f s < T :=
    lt_of_not_ge fun hu' => (not_le_of_gt hu) (hmin ⟨hu.le.trans hs,hu'⟩)
  refine ⟨t,hs,ht,hprev,?_⟩
  rcases t.property.1.eq_or_lt with he|hl
  · exact Or.inr he.symm
  left
  have h := hl.le.trans t.property.2
  have he : Continuous (IccExtend h f) := continuous_IccExtend_iff.mpr hf
  have ha : T ∈ Icc (IccExtend h f l) (IccExtend h f t.val) := by
    rw [IccExtend_left,IccExtend_of_mem h f t.property]
    exact ⟨(hprev ⟨l,left_mem_Icc.mpr h⟩ hl).le,ht⟩
  obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc hl.le he.continuousOn ha
  have hv'' : v ∈ Icc l r := ⟨hv.1,hv.2.trans t.property.2⟩
  rw [IccExtend_of_mem h f hv''] at hv'
  rcases hv.2.eq_or_lt with hh|hh
  · exact (congrArg f (show t = ⟨v,hv''⟩ from Subtype.ext hh.symm)).trans hv'
  · exact False.elim ((hprev ⟨v,hv''⟩ hh).ne hv')

end PhiPlane
end Critical.Shield.Prescribed
