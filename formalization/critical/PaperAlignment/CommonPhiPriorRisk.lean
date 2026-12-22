import PaperAlignment.CommonPhiPriorExclude

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiPriorRiskFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



/-- Only the first exceptional event is charged. -/
def FirstBound (k : ℕ) (D : ℝ) :=
  ∀ j < k, ∀ i, (Q₀).real (h.safe j ∩ h.localFailure j i) ≤ Real.exp (-(D+13)*n)

theorem safe_antitone {i j : ℕ} (hi : i ≤ j) : h.safe j ⊆ h.safe i := by
  intro z hz hbad
  apply hz
  rcases hbad with hh|hh
  · exact Or.inl hh
  obtain ⟨l,hl,he⟩ := mem_iUnion₂.mp hh
  exact Or.inr (mem_iUnion₂.mpr ⟨l,Finset.mem_range.mpr
    ((Finset.mem_range.mp hl).trans_le hi),he⟩)

theorem first_exit (k : ℕ) :
    (h.safe k)ᶜ ⊆ h.clip ∪ ⋃ j ∈ Finset.range k, h.safe j ∩ h.fault j := by
  intro z hz
  by_cases hc : z ∈ h.clip
  · exact Or.inl hc
  by_contra hb
  apply hz
  have hf (i : ℕ) (hi : i ≤ k) : z ∈ h.safe i := by
    induction i with
    | zero => simp [safe,hc]
    | succ i ih =>
      have hh := ih (Nat.le_of_succ_le hi)
      intro hu
      rcases hu with hu|hu
      · exact hc hu
      obtain ⟨l,hl,he⟩ := mem_iUnion₂.mp hu
      rcases (Nat.le_of_lt_succ (Finset.mem_range.mp hl)).eq_or_lt with rfl|hl'
      · exact hb (Or.inr (mem_iUnion₂.mpr ⟨l,Finset.mem_range.mpr hi,hh,he⟩))
      exact hh (Or.inr (mem_iUnion₂.mpr ⟨l,Finset.mem_range.mpr hl',he⟩))
  exact hf k le_rfl

theorem first_fault_probability (j : ℕ) :
    (Q₀).real (h.safe j ∩ h.fault j) ≤
      ∑ i, (Q₀).real (h.safe j ∩ h.localFailure j i) := by
  refine (measureReal_mono ?_).trans (measureReal_iUnion_fintype_le
    (fun i => h.safe j ∩ h.localFailure j i))
  rintro z ⟨hs,y,hy⟩
  exact mem_iUnion.mpr ⟨(a.grid.tiles j).label y,hs,y,(a.grid.tiles j).near y,hy⟩

open private time_count from PaperAlignment.CommonPhiDynamic

theorem first_price (hk : k ≤ a.grid.k) (ha : |q.setup.loss.K| ≤ n)
    (hc : (supply P).real (changed φ (Seed.copy W 0) (B/2) h.toPosition.data.i) ≤
      Real.exp (-(D+3)*n)) (he : h.FirstBound k D) :
    (supply P).real (h.safe k)ᶜ ≤ Real.exp (-(D+2)*n) := by
  let T := Real.exp (5*n)
  let F := Real.exp (-(D+13)*n)
  have ht : 0 ≤ T := (Real.exp_pos _).le
  have hf : 0 ≤ F := (Real.exp_pos _).le
  have hl (j) (hj : j ∈ Finset.range k) :
      (supply P).real (h.safe j ∩ h.fault j) ≤ T*F := by
    have hu := Finset.mem_range.mp hj
    have hh := hu.trans_le hk
    refine (h.first_fault_probability j).trans ((Finset.sum_le_sum
      (fun i _ => he j hu i)).trans ?_)
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hn := cell_count a.grid j hh (by norm_num) (a.start 0).hb
      (record_length a.pos 0).ge a.pos.le (a.start 0).offset q.setup.short
    rw [record_length] at hn
    exact mul_le_mul_of_nonneg_right hn hf
  have hb : (supply P).real (⋃ j ∈ Finset.range k, h.safe j ∩ h.fault j) ≤
      Real.exp (-(D+3)*n) := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hl).trans ?_)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    have hi : (k:ℝ) ≤ a.grid.k := by exact_mod_cast hk
    refine (mul_le_mul_of_nonneg_right (hi.trans (time_count a ha)) (mul_nonneg ht hf)).trans_eq ?_
    unfold T F
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  refine (measureReal_mono (h.first_exit k)).trans ?_
  refine (measureReal_union_le _ _).trans ((add_le_add hc hb).trans ?_)
  rw [← two_mul]
  have h₂ : 2 ≤ Real.exp n := by linarith only [a.large,Real.add_one_le_exp n]
  refine (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

end PhiPlane
end Critical.Shield.Prescribed
