import PaperAlignment.CommonPhiCapClosed

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiCapBoxFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem coupling_pos (d : 𝓧) : 0 < d.val.2.1.2.1 := by
  let h := (plane d).toPosition
  have he : 0 < d.val.2.1.2.1 * Real.sqrt (-d.val.1) :=
    Real.pi_pos.trans_le h.inside.strength.1
  exact pos_of_mul_pos_left he (Real.sqrt_nonneg _)

def ratio (d : 𝓧) :=
  1/(coefficient Gₐ * (-d.val.1) * d.val.2.1.2.1^2) - 1

theorem ratio_continuous : Continuous (ratio (a:=a) (hₐ:=hₐ)) := by
  by_cases he : coefficient Gₐ = 0
  · unfold ratio
    simp [he,continuous_const]
  unfold ratio
  refine Continuous.sub (Continuous.div continuous_const ?_ ?_) continuous_const
  · fun_prop
  exact fun d => mul_ne_zero (mul_ne_zero he (plane d).toPosition.pos.ne')
    (sq_pos_of_pos (coupling_pos d)).ne'

def separation (i k : Fin 4) (d : 𝓧) := |G d.val.2.1 i k - Gₐ i k|

theorem separation_continuous (i k : Fin 4) :
    Continuous (separation (a:=a) (hₐ:=hₐ) i k) := by
  unfold separation
  simp only [G,Matrix.of_apply]
  fun_prop

/-- All three closed conditions at fixed reference, with both sides of
every insertion. The ambient compact set carries the mass margin and
kinetic subcube. -/
def core (A x₀ : ℝ) : Set 𝓧 :=
  capped (3*A/4) ∩ {d | |ratio d| ≤ 3*x₀/4} ∩
    {d | ∀ i k, separation i k d ≤ (n^4)⁻¹/2}

def room (A x₀ : ℝ) : Set 𝓧 :=
  strict A ∩ {d | |ratio d| < x₀} ∩
    {d | ∀ i k, separation i k d < (n^4)⁻¹}

include p in
theorem core_closed (A x₀ : ℝ) : IsClosed (core (a:=a) (hₐ:=hₐ) A x₀) := by
  refine ((capped_closed p _).inter (isClosed_le ratio_continuous.abs continuous_const)).inter ?_
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun k =>
    isClosed_le (separation_continuous i k) continuous_const

include p in
theorem room_open (A x₀ : ℝ) : IsOpen (room (a:=a) (hₐ:=hₐ) A x₀) := by
  refine ((strict_open p _).inter (isOpen_lt ratio_continuous.abs continuous_const)).inter ?_
  simp only [Set.setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun k =>
    isOpen_lt (separation_continuous i k) continuous_const

theorem core_room {A x₀ : ℝ} (hA : 0 < A) (hx : 0 < x₀) :
    core (a:=a) (hₐ:=hₐ) A x₀ ⊆ room A x₀ := by
  rintro d ⟨⟨hc,hr⟩,hm⟩
  have ht : threshold (3*A/4) d < threshold A d :=
    mul_lt_mul_of_pos_right (by linarith only [hA]) (sq_pos_of_pos (coupling_pos d))
  refine ⟨⟨fun j hj t hu => (hc j hj t hu).trans_lt ht,
    hr.trans_lt (show 3*x₀/4 < x₀ by linarith only [hx])⟩,?_⟩
  exact fun i k => (hm i k).trans_lt (half_lt_self (by have := a.pos; positivity))

include p in
theorem compact_neighborhood {A x₀ : ℝ} (hA : 0 < A) (hx : 0 < x₀)
    {K : Set 𝓧} (hK : IsCompact K) :
    IsCompact (K ∩ core A x₀) ∧
    ∃ η > 0, Metric.cthickening η (K ∩ core A x₀) ⊆ room A x₀ := by
  have hc := hK.inter_right (core_closed p A x₀)
  exact ⟨hc,hc.exists_cthickening_subset_open (room_open p A x₀)
    (fun _ hd => core_room hA hx hd.2)⟩

end PhiInputs
end Critical.Shield.Prescribed
