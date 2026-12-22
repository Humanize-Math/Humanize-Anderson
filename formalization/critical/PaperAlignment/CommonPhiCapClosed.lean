import PaperAlignment.CommonPhiCapLimit

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiCapClosedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace PhiInputs
variable {hₐ : matrixCube Gₐ (1/8)} {X : ℝ} (p : a.Account X)
  {j : ℕ} (hj : j ≤ a.grid.k)
local notation "α₀" => matrixHeat Gₐ hₐ
local notation "𝓧" => PhiInputs a hₐ
local notation "𝓘" => Subtype (a.grid.arc j)

def threshold (A : ℝ) (d : 𝓧) := A * d.val.2.1.2.1^2

theorem threshold_continuous (A : ℝ) : Continuous (threshold (a:=a) (hₐ:=hₐ) A) := by
  unfold threshold
  fun_prop

def capped (A : ℝ) : Set 𝓧 :=
  {d | ∀ (j : ℕ) (hj : j ≤ a.grid.k) (t : a.grid.arc j),
    t.val ≤ -(n/100) → |amplitude hj d t| ≤ threshold A d}

def strict (A : ℝ) : Set 𝓧 :=
  {d | ∀ (j : ℕ) (hj : j ≤ a.grid.k) (t : a.grid.arc j),
    t.val ≤ -(n/100) → |amplitude hj d t| < threshold A d}

include p in
theorem capped_closed (A : ℝ) : IsClosed (capped (a:=a) (hₐ:=hₐ) A) := by
  unfold capped
  rw [Set.setOf_forall]
  refine isClosed_iInter fun j => ?_
  rw [Set.setOf_forall]
  refine isClosed_iInter fun hj => ?_
  rw [Set.setOf_forall]
  refine isClosed_iInter fun t => ?_
  by_cases ht : t.val ≤ -(n/100)
  · simp only [ht,true_implies]
    exact isClosed_le (((amplitude_joint (hₐ:=hₐ) p hj).comp
      (continuous_id.prodMk continuous_const)).abs) (threshold_continuous A)
  simp [ht]

include p in
theorem strict_face_open (A : ℝ) :
    IsOpen {d : 𝓧 | ∀ t : 𝓘, t.val ≤ -(n/100) → |amplitude hj d t| < threshold A d} := by
  letI : CompactSpace 𝓘 := isCompact_iff_compactSpace.mp isCompact_Icc
  let F : Set (𝓧 × 𝓘) :=
    {z | z.2.val ≤ -(n/100) ∧ threshold A z.1 ≤ |amplitude hj z.1 z.2|}
  have hf : IsClosed F := (isClosed_le (continuous_subtype_val.comp continuous_snd)
    continuous_const).inter (isClosed_le ((threshold_continuous A).comp continuous_fst)
      (amplitude_joint p hj).abs)
  have he : {d : 𝓧 | ∀ t : 𝓘, t.val ≤ -(n/100) → |amplitude hj d t| < threshold A d} =
      (Prod.fst '' F)ᶜ := by
    ext d
    constructor
    · rintro hd ⟨⟨d',t⟩,⟨ht,hh⟩,rfl⟩
      exact not_le_of_gt (hd t ht) hh
    intro hd t ht
    exact lt_of_not_ge fun h => hd ⟨(d,t),⟨ht,h⟩,rfl⟩
  rw [he]
  exact (isClosedMap_fst_of_compactSpace _ hf).isOpen_compl

include p in
theorem strict_open (A : ℝ) : IsOpen (strict (a:=a) (hₐ:=hₐ) A) := by
  let F := fun j : Fin (a.grid.k+1) => {d : 𝓧 | ∀ t : a.grid.arc j.val,
    t.val ≤ -(n/100) → |amplitude (Nat.le_of_lt_succ j.isLt) d t| < threshold A d}
  have he : strict (a:=a) (hₐ:=hₐ) A = ⋂ j, F j := by
    ext d
    simp only [strict,F,Set.mem_setOf_eq,Set.mem_iInter]
    exact ⟨fun h j => h j.val _,fun h j hj => h ⟨j,Nat.lt_succ_of_le hj⟩⟩
  rw [he]
  exact isOpen_iInter_of_finite fun j => strict_face_open p (Nat.le_of_lt_succ j.isLt) A

include p in
theorem compact_capped (A : ℝ) {K : Set 𝓧} (hK : IsCompact K) :
    IsCompact (K ∩ capped A) :=
  hK.inter_right (capped_closed p A)

end PhiInputs
end Critical.Shield.Prescribed
