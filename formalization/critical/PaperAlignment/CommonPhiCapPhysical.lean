import PaperAlignment.CommonPhiCapAnchor

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiCapPhysicalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace PhysicalCap
variable {hₐ : matrixCube Gₐ (1/8)} {X : ℝ} (p : a.Account X)
local notation "𝓧" => PhiInputs a hₐ
local notation "Bare" => ℝ × State

/-- Ambient coordinates are (L,c,q,G-I). Here q is the variance. -/
def fromVariance (u : Bare) := input u.1 (u.2.1,Real.sqrt u.2.2.1,u.2.2.2)

theorem fromVariance_continuous : Continuous fromVariance := by
  unfold fromVariance input
  fun_prop

def interiorPoint (a : Gauge W φ m B n) (hₐ : matrixCube Gₐ (1/8)) (u : Bare) : Prop :=
  0 < u.2.2.1 ∧ ∀ᶠ z in 𝓝 (fromVariance u), PhiPlane a hₐ z

def physical (a : Gauge W φ m B n) (hₐ : matrixCube Gₐ (1/8)) (A x₀ : ℝ) : Set Bare :=
  {u | 0 < u.2.2.1} ∩ fromVariance ⁻¹' (Subtype.val '' (PhiInputs.core (a:=a) (hₐ:=hₐ) A x₀))

def expanded (a : Gauge W φ m B n) (hₐ : matrixCube Gₐ (1/8)) (A x₀ : ℝ) : Set Bare :=
  {u | 0 < u.2.2.1} ∩ fromVariance ⁻¹' (Subtype.val '' (PhiInputs.room (a:=a) (hₐ:=hₐ) A x₀))

include p in
theorem physical_compact (A x₀ : ℝ) {K : Set Bare} (hK : IsCompact K)
    (hi : ∀ u ∈ K, interiorPoint a hₐ u) :
    IsCompact (K ∩ physical a hₐ A x₀) := by
  obtain ⟨S,hs,he⟩ := (isClosed_induced_iff (f := (Subtype.val : 𝓧 → Input))).mp
    (PhiInputs.core_closed p A x₀)
  have heq : K ∩ physical a hₐ A x₀ = K ∩ fromVariance ⁻¹' S := by
    ext u
    constructor
    · rintro ⟨hu,_,v,hv,hvu⟩
      rw [← he] at hv
      exact ⟨hu,show fromVariance u ∈ S from hvu ▸ (show v.val ∈ S from hv)⟩
    rintro ⟨hu,hv⟩
    obtain ⟨hg,hw⟩ := hi u hu
    exact ⟨hu,hg,⟨fromVariance u,hw⟩,he ▸ (show (⟨fromVariance u,hw⟩ : 𝓧) ∈ Subtype.val ⁻¹' S from hv),rfl⟩
  rw [heq]
  exact hK.inter_right (hs.preimage fromVariance_continuous)

include p in
theorem expanded_open (A x₀ : ℝ) : IsOpen (expanded a hₐ A x₀) := by
  have he : IsOpen {w : Input | ∀ᶠ u in 𝓝 w, PhiPlane a hₐ u} := by
    have hu : {w : Input | ∀ᶠ u in 𝓝 w, PhiPlane a hₐ u} =
        interior {w : Input | PhiPlane a hₐ w} := by
      ext w
      exact mem_interior_iff_mem_nhds.symm
    rw [hu]
    exact isOpen_interior
  have hs : IsOpen {u : Bare | 0 < u.2.2.1} :=
    isOpen_lt continuous_const (by fun_prop)
  exact hs.inter ((he.isOpenMap_subtype_val _ (PhiInputs.room_open p A x₀)).preimage
    fromVariance_continuous)

theorem physical_subset {A x₀ : ℝ} (hA : 0 < A) (hx : 0 < x₀) :
    physical a hₐ A x₀ ⊆ expanded a hₐ A x₀ := by
  rintro u ⟨h,v,hv,he⟩
  exact ⟨h,v,PhiInputs.core_room hA hx hv,he⟩

include p in
theorem compact_tube {A x₀ : ℝ} (hA : 0 < A) (hx : 0 < x₀)
    {K : Set Bare} (hK : IsCompact K) (hi : ∀ u ∈ K, interiorPoint a hₐ u) :
    IsCompact (K ∩ physical a hₐ A x₀) ∧ IsOpen (expanded a hₐ A x₀) ∧
    ∃ η > 0, Metric.cthickening η (K ∩ physical a hₐ A x₀) ⊆ expanded a hₐ A x₀ := by
  have hc := physical_compact p A x₀ hK hi
  have ho := expanded_open (hₐ:=hₐ) p A x₀
  exact ⟨hc,ho,hc.exists_cthickening_subset_open ho
    (fun _ hd => physical_subset hA hx hd.2)⟩

end PhysicalCap
end Critical.Shield.Prescribed
