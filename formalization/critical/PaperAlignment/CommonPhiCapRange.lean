import PaperAlignment.CommonPhiCapValue

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiCapRangeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Tangent VaryMatrix Lifts Tangent.Radii
open scoped ContinuousMap
namespace AnchorSite
variable {i : Cutoff} (p : AnchorSite a i x Gₐ) {θ : ℝ} (fit : Fit n n θ) (hβ : β ≤ 1/100)
local notation "Bloc" => Tangent.Match.Velocity MatrixData
local notation "endIndex" => Tangent.Radii.count n n θ
local notation "rad" => Tangent.Radii.radius n n θ
local notation "ρ₀" => p.interior.phiPlane p.lower p.upper p.matrix

/-- We include every face whose interval intersects the prefix. In
particular, coinciding left and right radii of an insertion produce
two values, each evaluated with its own intervening operator. -/
def capRange : Set ℝ :=
  ⋃ j : Fin (a.grid.k+1),
    (fun u => |(ρ₀).capValue (Nat.le_of_lt_succ j.isLt) u|) ''
      {u : a.grid.arc j.val | u.val ≤ -(n/100)}

theorem capRange_mem {b : ℝ} :
    b ∈ p.capRange ↔ ∃ (j : ℕ) (hj : j ≤ a.grid.k) (u : a.grid.arc j),
      u.val ≤ -(n/100) ∧ |(ρ₀).capValue hj u| = b := by
  constructor
  · intro hb
    obtain ⟨j,u,hu,he⟩ := Set.mem_iUnion.mp hb
    exact ⟨j.val,Nat.le_of_lt_succ j.isLt,u,hu,he⟩
  rintro ⟨j,hj,u,hu,he⟩
  exact Set.mem_iUnion.mpr ⟨⟨j,Nat.lt_succ_of_le hj⟩,u,hu,he⟩

theorem capRange_compact : IsCompact p.capRange := by
  apply isCompact_iUnion
  intro j
  letI : CompactSpace (a.grid.arc j.val) := isCompact_iff_compactSpace.mp isCompact_Icc
  have hc : IsClosed {u : a.grid.arc j.val | u.val ≤ -(n/100)} :=
    isClosed_le continuous_subtype_val continuous_const
  exact hc.isCompact.image ((ρ₀).cap_continuous _).abs

theorem capRange_nonempty : p.capRange.Nonempty := by
  let u : a.grid.arc (terminalFace a) := ⟨-(n/100),p.arc⟩
  exact ⟨_,p.capRange_mem.mpr ⟨_,p.index,u,le_rfl,rfl⟩⟩

def peakCap := sSup p.capRange

theorem peakCap_mem : p.peakCap ∈ p.capRange := by
  obtain ⟨u,hu,hh⟩ := p.capRange_compact.exists_isMaxOn p.capRange_nonempty
    (continuousOn_id : ContinuousOn id p.capRange)
  have he : p.peakCap = u := le_antisymm
    (csSup_le p.capRange_nonempty (fun _ hx => hh hx)) (le_csSup p.capRange_compact.bddAbove hu)
  rwa [he]

theorem below_peak {j : ℕ} (hj : j ≤ a.grid.k) (u : a.grid.arc j) (hu : u.val ≤ -(n/100)) :
    |(ρ₀).capValue hj u| ≤ p.peakCap :=
  le_csSup p.capRange_compact.bddAbove (p.capRange_mem.mpr ⟨j,hj,u,hu,rfl⟩)

theorem strict_cap_iff (A : ℝ) :
    p.peakCap < A*x.2.1^2 ↔ ∀ (j : ℕ) (hj : j ≤ a.grid.k) (u : a.grid.arc j),
      u.val ≤ -(n/100) → |(ρ₀).capValue hj u| < A*x.2.1^2 := by
  constructor
  · exact fun h _ hj u hu => (p.below_peak hj u hu).trans_lt h
  intro h
  obtain ⟨j,hj,u,hu,he⟩ := p.capRange_mem.mp p.peakCap_mem
  exact he ▸ h j hj u hu

theorem strict_cap_margin (A : ℝ) :
    p.peakCap < A*x.2.1^2 ↔ ∃ η > 0, ∀ (j : ℕ) (hj : j ≤ a.grid.k) (u : a.grid.arc j),
      u.val ≤ -(n/100) → |(ρ₀).capValue hj u| ≤ (A-η)*x.2.1^2 := by
  have hg := sq_pos_of_pos p.interior.coupling
  constructor
  · intro h
    refine ⟨(A*x.2.1^2-p.peakCap)/x.2.1^2,div_pos (sub_pos.mpr h) hg,?_⟩
    intro j hj u hu
    rw [sub_mul,div_mul_cancel₀ _ hg.ne',sub_sub_cancel]
    exact p.below_peak hj u hu
  rintro ⟨η,hη,h⟩
  exact (p.strict_cap_iff A).mpr fun j hj u hu =>
    (h j hj u hu).trans_lt (mul_lt_mul_of_pos_right (sub_lt_self _ hη) hg)

end AnchorSite
end Critical.Shield.Prescribed
