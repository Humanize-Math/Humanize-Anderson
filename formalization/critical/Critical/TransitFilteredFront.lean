import Critical.TransitSparseTariff
import Critical.TransitFilteredScale

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFilteredFrontInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input}
variable {x y : ℝ} (p : s.Shot y) (r : s.Shot x) (h : s.Room w)
local notation "a₀" => h.contact p.bound p.arc
local notation "b₀" => h.contact r.bound r.arc
local notation "i₀" => s.grid.firstFace x
local notation "j₀" => s.grid.firstFace y
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "ν" => (Measure.restrict ν₀ (h.safe j₀))


namespace Sparse
open scoped Classical

/-- After this index the inserted heat convolutions have at least twice
the time used to measure the earlier block. -/
def Broad (s : Gauge W φ m B A) (x : ℝ) (l : ℕ) :=
  Real.exp (2*x)/8 ≤ s.grid.t (l+1)/(⌊A⌋₊:ℝ)^2

private theorem junction_exists (s : Gauge W φ m B A) (x y : ℝ) :
    ∃ k : ℕ, (s.grid.firstFace x ≤ k ∧ Broad s x k) ∨ k = s.grid.firstFace y := ⟨s.grid.firstFace y,Or.inr rfl⟩

def junction (s : Gauge W φ m B A) (x y : ℝ) :=
  Nat.find (junction_exists s x y)

local notation "k₀" => junction s x y

theorem junction_upper (s : Gauge W φ m B A) (x y : ℝ) : junction s x y ≤ s.grid.firstFace y :=
  Nat.find_min' (junction_exists s x y) (Or.inr rfl)

theorem junction_lower (s : Gauge W φ m B A) {x y : ℝ} (hi : s.grid.firstFace x ≤ s.grid.firstFace y) : s.grid.firstFace x ≤ junction s x y := by
  rcases Nat.find_spec (junction_exists s x y) with hd|hd
  · exact hd.1
  exact hi.trans hd.ge

include p in
theorem broad_iff {l : ℕ} (hi : i₀ ≤ l) (hl : l < j₀) :
    Broad s x l ↔ k₀ ≤ l := by
  refine ⟨fun h => Nat.find_min' (junction_exists s x y) (Or.inl ⟨hi,h⟩), fun he => ?_⟩
  rcases Nat.find_spec (junction_exists s x y) with hd|hd
  · exact hd.2.trans (div_le_div_of_nonneg_right
      (s.grid.increasing (Nat.succ_le_succ he) (hl.trans_le p.bound)) (sq_nonneg _))
  exact False.elim ((not_le.mpr hl) (hd.ge.trans he))

theorem broad_warms {k : ℕ} (hj : k ≤ j₀)
    (hb : ∀ l ∈ Finset.Ico k (j₀), Broad s x l) (z : ℕ → Ω) :
    Warms (warm_pos (b₀).positive) (price s k j₀) (leak ⌊A⌋₊ * price s k j₀)
      (s.potentialAt j₀ w z - s.potentialAt k w z) := by
  suffices hh : ∀ j, k ≤ j → j ≤ j₀ →
      Warms (warm_pos (b₀).positive) (price s k j) (leak ⌊A⌋₊ * price s k j)
        (s.potentialAt j w z - s.potentialAt k w z) from hh _ hj le_rfl
  intro j hj₁
  induction hj₁ with
  | refl => intro; simpa [price] using warms_zero (warm_pos (b₀).positive)
  | @step j hle ih =>
    intro he
    have hu := hb j (Finset.mem_Ico.mpr ⟨hle,he⟩)
    have hh : (b₀).S/16 ≤ s.grid.t (j+1)/(⌊A⌋₊:ℝ)^2 := by
      rw [r.contact_exp h]
      exact le_trans (div_le_div_of_nonneg_left (Real.exp_pos _).le
        (by norm_num : (0:ℝ) < 8) (by norm_num)) hu
    rw [h.evolve,add_sub_right_comm,price,Finset.sum_Ico_succ_top hle,mul_add]
    exact (ih (Nat.le_of_succ_le he)).add (warm_update h j z hh)

theorem warm_suffix (hi : i₀ ≤ j₀) (z : ℕ → Ω) :
    Warms (warm_pos (b₀).positive) (price s k₀ j₀) (leak ⌊A⌋₊ * price s k₀ j₀)
      ((a₀).b.V z - s.potentialAt k₀ w z) := by
  have hh := junction_lower s hi
  have hu := broad_warms r h (junction_upper s x y)
    (fun l hl => (broad_iff p (hh.trans (Finset.mem_Ico.mp hl).1)
      (Finset.mem_Ico.mp hl).2).mpr (Finset.mem_Ico.mp hl).1) z
  rw [h.potential (j₀)] at hu
  exact hu

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
