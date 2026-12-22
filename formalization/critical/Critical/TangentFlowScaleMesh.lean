import Critical.TangentFlowScale
import Critical.TangentFlowMesh


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowScaleMeshFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open Match (project tensor indices)
open TwoLoop.Physical (bowl diff matrix)
open TwoLoop.Return.Difference.Fourth (remainder Estimate)
open Set
local notation "F" => (I → ℝ)
variable {f g : F} {U : ℝ → F} {A B C D s : ℝ}

variable {r : ℝ} {Y : ℕ → ℝ → F} {tick : ℕ → ℝ} {i j : ℕ} {J : ℕ → ℝ}

theorem mesh_variation (ha : 0 ≤ A) (hm : Monotone tick)
    (hi : r ∈ Set.Icc (tick i) (tick (i+1))) (hj : t ∈ Set.Icc (tick j) (tick (j+1)))
    (hs : r ≤ t) (hn : i ≤ j)
    (hf : ∀ l ∈ Set.Icc i j, ∀ b c : ℝ, b ≤ c →
      Set.Icc b c ⊆ Set.Icc (tick l) (tick (l+1)) →
      Set.Icc b c ⊆ Set.Icc r t → Variation (Y l c-Y l b) A B ((c-b)*C))
    (hc : ∀ l ∈ Set.Ico i j,
      Variation (Y (l+1) (tick (l+1)) - Y l (tick (l+1))) A B (J l*C)) :
    Variation (Y j t - Y i r) A B (fare J i j r t*C) := by
  induction j, hn using Nat.le_induction generalizing t with
  | base =>
    have hu := hf _ ⟨le_rfl,le_rfl⟩ _ _ hs (Set.Icc_subset_Icc hi.1 hj.2) Set.Subset.rfl
    simpa only [fare,Finset.Ico_self,Finset.sum_empty,zero_add,add_zero] using hu
  | succ j h ih =>
    have hr := hi.2.trans (hm (Nat.succ_le_succ h))
    have he := hc j ⟨h,lt_add_one _⟩
    have hu := ih (Set.right_mem_Icc.mpr (hm (Nat.le_succ j))) hr
      (fun l hl b c hbc hlc hv => hf l ⟨hl.1,hl.2.trans (Nat.le_succ _)⟩ b c hbc hlc
        (hv.trans (Set.Icc_subset_Icc le_rfl hj.1)))
      (fun l hl => hc l ⟨hl.1,hl.2.trans (Nat.lt_succ_self _)⟩)
    have hv := hf (j+1) ⟨h.trans (Nat.le_succ _),le_rfl⟩ _ _ hj.1
      (Set.Icc_subset_Icc le_rfl hj.2) (Set.Icc_subset_Icc hr le_rfl)
    rw [fare_step h _ _ (tick (j+1)),add_mul,add_mul]
    have hh := (hu.add he ha).add hv ha
    rw [show Y j (tick (j+1)) - Y i r + (Y (j+1) (tick (j+1)) - Y j (tick (j+1))) +
      (Y (j+1) t - Y (j+1) (tick (j+1))) = Y (j+1) t - Y i r by abel] at hh
    exact hh


end Critical.Tangent.Cubic
