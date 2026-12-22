import PaperAlignment.FormLastDiagonal

/-! Compactness for a countable array of centres. Each column either
converges in Euclidean coordinates or eventually leaves every ball. -/
noncomputable section
namespace Critical.Shield.Alarm.Selection.Centres
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Topology Set Classical
open scoped FixedMass NNReal InnerProductSpace
local instance centreLimitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

local notation "X₄" => Coordinates 4
variable {K : ℕ}

def shrink (x : X₄) : X₄ := (1+‖x‖)⁻¹ • x

theorem norm_shrink (x : X₄) :
    1 - ‖shrink x‖ = (1+‖x‖)⁻¹ := by
  rw [shrink,norm_smul,Real.norm_of_nonneg (by positivity)]
  have he : 0 < 1+‖x‖ := by positivity
  field_simp
  <;> ring

def expand (y : X₄) := (1-‖y‖)⁻¹ • y

theorem undo (x : X₄) : expand (shrink x) = x := by
  rw [expand,norm_shrink,inv_inv,shrink,smul_smul,mul_inv_cancel₀ (by positivity),one_smul]

def Settles (u : ℕ → X₄) (x : X₄) :=
  Tendsto u atTop (𝓝 x) ∨ ∀ M : ℝ, 0 ≤ M → ∀ᶠ n in atTop, M < ‖u n‖

theorem release {u : ℕ → X₄} {y : X₄}
    (h : Tendsto (shrink ∘ u) atTop (𝓝 y)) : Settles u (expand y) := by
  have he := (tendsto_const_nhds (x := (1:ℝ))).sub h.norm
  by_cases hy : 1-‖y‖ = 0
  · right
    intro M hM
    rw [hy] at he
    filter_upwards [he.eventually (gt_mem_nhds (by positivity : 0 < (1+M)⁻¹))] with n hn
    simp only [Function.comp_apply,norm_shrink] at hn
    by_contra! hle
    apply not_le_of_gt hn
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (add_le_add le_rfl hle)
  · left
    refine ((he.inv₀ hy).smul h).congr' (.of_forall fun n => ?_)
    exact undo (u n)

theorem extract (p : ℕ → ℕ → Fin K → X₄) :
    ∃ (ρ : ℕ → ℕ) (c : ℕ → Fin K → X₄), StrictMono ρ ∧
      ∀ d i, Settles (fun n => p (ρ n) d i) (c d i) := by
  let G := ↥(Metric.closedBall (0 : X₄) 1)
  letI : CompactSpace G := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let z (n : ℕ) (i : ℕ × Fin K) : G := ⟨shrink (p n i.1 i.2),by
    rw [Metric.mem_closedBall,dist_zero_right]
    have hn := norm_shrink (p n i.1 i.2)
    linarith only [hn,show 0 ≤ (1+‖p n i.1 i.2‖)⁻¹ by positivity]⟩
  obtain ⟨y,_,ρ,hρ,ht⟩ := (isCompact_univ (X := (ℕ × Fin K) → G)).tendsto_subseq
    (fun n => mem_univ (z n))
  refine ⟨ρ,fun d i => expand (y (d,i)).val,hρ,fun d i => release ?_⟩
  exact continuous_subtype_val.continuousAt.tendsto.comp
    ((continuous_apply (d,i)).continuousAt.tendsto.comp ht)

end Critical.Shield.Alarm.Selection.Centres
