import Critical.TangentThirdDuhamel


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowMeshFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

variable {D g H M r : ℝ} {Y : ℕ → ℝ → Channels Ω} {tick : ℕ → ℝ}
  {i j : ℕ} {J : ℕ → ℝ}

/-- The two debits at a single change of the active mask. -/
structure Change (μ : Measure Ω) (g H t : ℝ) (U V : Channels Ω) (J : ℝ) : Prop where
  positive : 0 ≤ J
  cubic : Price (radiusTime t) (J*g^3*H) (third μ V - third μ U)
  scalar : ‖variance μ V - variance μ U‖ ≤ J*g^3*H

def fare (J : ℕ → ℝ) (i j : ℕ) (r t : ℝ) := t-r + ∑ l ∈ Finset.Ico i j, J l

theorem fare_step (h : i ≤ j) (J : ℕ → ℝ) (r s t : ℝ) :
    fare J i (j+1) r t = (fare J i j r s+J j)+(t-s) := by
  rw [fare,fare,Finset.sum_Ico_succ_top h]
  ring

theorem mesh_route (hm : Monotone tick)
    (hi : r ∈ Set.Icc (tick i) (tick (i+1))) (hj : t ∈ Set.Icc (tick j) (tick (j+1)))
    (hs : r ≤ t) (hn : i ≤ j)
    (hf : ∀ l ∈ Set.Icc i j, ∀ b c : ℝ, b ≤ c →
      Set.Icc b c ⊆ Set.Icc (tick l) (tick (l+1)) →
      Set.Icc b c ⊆ Set.Icc r t → Smooth μ a (Y l) D g H M b c)
    (hc : ∀ l ∈ Set.Ico i j, Change μ g H (tick (l+1))
      (Y l (tick (l+1))) (Y (l+1) (tick (l+1))) (J l)) :
    Route μ D g H M r (Y i r) t (Y j t) (fare J i j r t) := by
  induction j, hn using Nat.le_induction generalizing t with
  | base =>
    have hu := hf _ ⟨le_rfl,le_rfl⟩ _ _ hs (Set.Icc_subset_Icc hi.1 hj.2) Set.Subset.rfl
    simpa only [fare,Finset.Ico_self,Finset.sum_empty,zero_add,add_zero] using
      Route.flow Route.start hu
  | succ j h ih =>
    have hr := hi.2.trans (hm (Nat.succ_le_succ h))
    have he := hc j ⟨h,lt_add_one _⟩
    have hu := ih (Set.right_mem_Icc.mpr (hm (Nat.le_succ j))) hr
      (fun l hl b c hbc hlc hv => hf l ⟨hl.1,hl.2.trans (Nat.le_succ _)⟩ b c hbc hlc
        (hv.trans (Set.Icc_subset_Icc le_rfl hj.1)))
      (fun l hl => hc l ⟨hl.1,hl.2.trans (Nat.lt_succ_self _)⟩)
    have hv := hf (j+1) ⟨h.trans (Nat.le_succ _),le_rfl⟩ _ _ hj.1
      (Set.Icc_subset_Icc le_rfl hj.2) (Set.Icc_subset_Icc hr le_rfl)
    rw [fare_step h _ _ (tick (j+1))]
    exact Route.flow (hu.change he.positive he.cubic he.scalar) hv


end Critical.Tangent.Cubic
