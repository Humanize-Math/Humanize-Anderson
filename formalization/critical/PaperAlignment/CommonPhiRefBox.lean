import PaperAlignment.CommonPhiRefClosed

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiRefBoxFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Lifts (MatrixData)
namespace MovingCap
local notation "Args" => (ℝ × State) × MatrixData
variable {X : ℝ} (p : a.Account X) {j : ℕ} (hj : j ≤ a.grid.k)
local notation "𝓘" => Subtype (a.grid.arc j)
local notation "𝓧" => Charts a

theorem reference_continuous : Continuous (reference (a:=a)) := by
  apply continuous_matrix
  intro i k
  simp only [reference,G,Matrix.of_apply]
  fun_prop

def ratio (d : 𝓧) := Real.sqrt (reference d).det /
  (TwoLoop.Return.d₀ * d.val.1.1 * d.val.1.2.2.1) - 1

theorem ratio_continuous : Continuous (ratio (a:=a)) := by
  have hd := TwoLoop.Return.d₀_range.1
  unfold ratio
  refine Continuous.sub (Continuous.div
    (Real.continuous_sqrt.comp (reference_continuous.matrix_det)) ?_ ?_) continuous_const
  · fun_prop
  intro d
  have hl : 0 < d.val.1.1 := by
    have hh := (plane d).toPosition.pos
    change 0 < - -d.val.1.1 at hh
    rwa [neg_neg] at hh
  exact mul_ne_zero (mul_ne_zero hd.ne' hl.ne') d.property.1.1.ne'

def separation (i k : Fin 4) (d : 𝓧) :=
  |G d.val.1.2 i k - reference d i k|

theorem separation_continuous (i k : Fin 4) :
    Continuous (separation (a:=a) i k) := by
  unfold separation reference
  simp only [G,Matrix.of_apply]
  fun_prop

/-- All three closed conditions with varying symmetric reference. -/
def core (A x₀ : ℝ) : Set 𝓧 :=
  capped (3*A/4) ∩ {d | |ratio d| ≤ 3*x₀/4} ∩
    {d | ∀ i k, separation i k d ≤ (n^4)⁻¹/2}

def room (A x₀ : ℝ) : Set 𝓧 :=
  strict A ∩ {d | |ratio d| < x₀} ∩
    {d | ∀ i k, separation i k d < (n^4)⁻¹}

include p in
theorem core_closed (A x₀ : ℝ) : IsClosed (core (a:=a) A x₀) := by
  refine ((capped_closed p _).inter (isClosed_le ratio_continuous.abs continuous_const)).inter ?_
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun k =>
    isClosed_le (separation_continuous i k) continuous_const

include p in
theorem room_open (A x₀ : ℝ) : IsOpen (room (a:=a) A x₀) := by
  refine ((strict_open p _).inter (isOpen_lt ratio_continuous.abs continuous_const)).inter ?_
  simp only [Set.setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun k =>
    isOpen_lt (separation_continuous i k) continuous_const

theorem core_room {A x₀ : ℝ} (hA : 0 < A) (hx : 0 < x₀) :
    core (a:=a) A x₀ ⊆ room A x₀ := by
  rintro d ⟨⟨hc,hr⟩,hm⟩
  have ht : threshold (3*A/4) d < threshold A d :=
    mul_lt_mul_of_pos_right (by linarith only [hA]) d.property.1.1
  refine ⟨⟨fun j hj t hu => (hc j hj t hu).trans_lt ht,
    hr.trans_lt (show 3*x₀/4 < x₀ by linarith only [hx])⟩,?_⟩
  exact fun i k => (hm i k).trans_lt (half_lt_self (by have := a.pos; positivity))
def physical (a : Gauge W φ m B n) (A x₀ : ℝ) : Set Args :=
  Subtype.val '' (core (a:=a) A x₀)
def expanded (a : Gauge W φ m B n) (A x₀ : ℝ) : Set Args :=
  Subtype.val '' (room (a:=a) A x₀)

include p in
theorem physical_compact (A x₀ : ℝ) {K : Set Args} (hK : IsCompact K)
    (hi : K ⊆ admissible a) : IsCompact (K ∩ physical a A x₀) := by
  obtain ⟨S,hs,he⟩ := (isClosed_induced_iff (f := (Subtype.val : 𝓧 → Args))).mp
    (core_closed p A x₀)
  have heq : K ∩ physical a A x₀ = K ∩ S := by
    ext u
    constructor
    · rintro ⟨hu,v,hv,hvu⟩
      rw [← he] at hv
      exact ⟨hu,hvu ▸ (show v.val ∈ S from hv)⟩
    rintro ⟨hu,hv⟩
    exact ⟨hu,⟨u,hi hu⟩,he ▸ (show (⟨u,hi hu⟩ : 𝓧) ∈ Subtype.val ⁻¹' S from hv),rfl⟩
  rw [heq]
  exact hK.inter_right hs

include p in
theorem expanded_open (A x₀ : ℝ) : IsOpen (expanded a A x₀) :=
  (admissible_open a).isOpenMap_subtype_val _ (room_open p A x₀)

theorem physical_subset {A x₀ : ℝ} (hA : 0 < A) (hx : 0 < x₀) :
    physical a A x₀ ⊆ expanded a A x₀ := by
  rintro u ⟨v,hv,he⟩
  exact ⟨v,core_room hA hx hv,he⟩

include p in
theorem compact_tube {A x₀ : ℝ} (hA : 0 < A) (hx : 0 < x₀)
    {K : Set Args} (hK : IsCompact K) (hi : K ⊆ admissible a) :
    IsCompact (K ∩ physical a A x₀) ∧ IsOpen (expanded a A x₀) ∧
    ∃ η > 0, Metric.cthickening η (K ∩ physical a A x₀) ⊆ expanded a A x₀ := by
  have hc := physical_compact p A x₀ hK hi
  have ho := expanded_open p A x₀
  exact ⟨hc,ho,hc.exists_cthickening_subset_open ho
    (fun _ hd => physical_subset hA hx hd.2)⟩

end MovingCap
end Critical.Shield.Prescribed
