import Critical.AnnulusFrozenPartition
import Mathlib.MeasureTheory.Measure.SeparableMeasure

noncomputable section
namespace Critical.Tangent.Even
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped ENNReal
set_option maxHeartbeats 190000

variable {α Γ : Type} [MeasurableSpace α] [MeasurableSpace Γ]
    {μ : Measure α} [IsProbabilityMeasure μ] {p : ℕ} {B ε : ℝ}
    {F : Γ → α → ℝ}
namespace Bound

theorem projected_cost_meas (hm : Measurable (Function.uncurry F)) {u : Γ → Γ} (hu : Measurable u) :
    Measurable (fun t => distanceCost μ p F t (u t)) := by
  have hh : Measurable (fun x : Γ × α => ‖F x.1 x.2 - F (u x.1) x.2‖^p) :=
    (hm.sub (hm.comp ((hu.comp measurable_fst).prodMk measurable_snd))).norm.pow_const p
  exact hh.stronglyMeasurable.integral_prod_right'.measurable

theorem finite_sections (ν : Measure Γ) [IsProbabilityMeasure ν]
    [MeasureTheory.IsSeparable μ] (hp : p ≠ 0)
    (hm : Measurable (Function.uncurry F)) (hb : ∀ t, Bound μ p (F t) B)
    (he : 0 < ε) :
    ∃ (n : ℕ) (T : Fin n → Γ) (u : Γ → Fin n), Measurable u ∧
      (∫ t, distanceCost μ p F t (T (u t)) ∂ν) ≤ ε^p := by
  haveI : Nonempty Γ := Measure.nonempty_of_neZero ν
  obtain ⟨T,u,hu,ht⟩ := dense_sections hp hm hb (half_pos he)
  let v (k : ℕ) (t : Γ) := T (min (u t) k)
  have hv (k : ℕ) : Measurable (v k) := (measurable_of_countable T).comp
    (measurable_of_countable (fun i => min i k) |>.comp hu)
  let G (k : ℕ) (t : Γ) := distanceCost μ p F t (v k t)
  let Y (t : Γ) := distanceCost μ p F t (T (u t))
  have hi (k : ℕ) : Measurable (G k) := projected_cost_meas hm (hv k)
  have hy : Measurable Y := projected_cost_meas hm ((measurable_of_countable T).comp hu)
  have hb' (k : ℕ) (t : Γ) : ‖G k t‖ ≤ (B+B)^p := by
    have h₀ : 0 ≤ G k t := integral_nonneg fun _ => pow_nonneg (norm_nonneg _) p
    rw [Real.norm_of_nonneg h₀]
    exact ((hb t).sub (hb (v k t)) hp).moment hp
  have hlim : Tendsto (fun k => ∫ t, G k t ∂ν) atTop (𝓝 (∫ t, Y t ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (B+B)^p)
      (fun k => (hi k).aestronglyMeasurable) (integrable_const _) (fun k => .of_forall (hb' k)) ?_
    filter_upwards with t
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (u t)] with k hk
    simp only [G,Y,v,min_eq_left hk]
  have hY : Integrable Y ν := (integrable_const ((ε/2)^p)).mono' hy.aestronglyMeasurable
    (.of_forall fun t => by
      have h₀ : 0 ≤ Y t := integral_nonneg fun _ => pow_nonneg (norm_nonneg _) p
      rw [Real.norm_of_nonneg h₀]
      exact ht t)
  have hlt : (∫ t, Y t ∂ν) < ε^p := by
    refine (integral_mono hY (integrable_const _) ht).trans_lt ?_
    simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
    exact pow_lt_pow_left₀ (half_lt_self he) (half_pos he).le hp
  obtain ⟨k,hk⟩ := (hlim.eventually (gt_mem_nhds hlt)).exists
  let c (i : ℕ) : Fin (k+1) := ⟨min i k,Nat.lt_succ_of_le (min_le_right _ _)⟩
  exact ⟨k+1,fun i => T i, c ∘ u,(measurable_of_countable c).comp hu,hk.le⟩

end Bound
end Critical.Tangent.Even
