import Critical.AnnulusEvenSections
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

def distanceCost (μ : Measure α) (p : ℕ) (F : Γ → α → ℝ) (t s : Γ) :=
  ∫ z, ‖F t z - F s z‖ ^ p ∂μ

theorem cost_meas (hm : Measurable (Function.uncurry F)) (s : Γ) :
    Measurable (fun t => distanceCost μ p F t s) := by
  have hh : Measurable (fun x : Γ × α => ‖F x.1 x.2 - F s x.2‖^p) :=
    (hm.sub (hm.comp (measurable_const.prodMk measurable_snd))).norm.pow_const p
  exact hh.stronglyMeasurable.integral_prod_right'.measurable

theorem dense_sections [Nonempty Γ] [MeasureTheory.IsSeparable μ] (hp : p ≠ 0)
    (hm : Measurable (Function.uncurry F)) (hb : ∀ t, Bound μ p (F t) B)
    (he : 0 < ε) :
    ∃ (T : ℕ → Γ) (u : Γ → ℕ), Measurable u ∧
      ∀ t, distanceCost μ p F t (T (u t)) ≤ ε^p := by
  classical
  letI : Fact (1 ≤ (p:ℝ≥0∞)) := ⟨by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp⟩
  letI : Fact ((p:ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  let g (t : Γ) : Lp ℝ p μ := (hb t).mem.toLp _
  let D := denseSeq (Set.range g)
  choose T hT using (fun i : ℕ => (D i).property)
  have hc : ∀ t, ∃ i, distanceCost μ p F t (T i) ≤ ε^p := by
    intro t
    obtain ⟨i,hi⟩ := (denseRange_denseSeq (Set.range g)).exists_dist_lt
      (⟨g t,t,rfl⟩ : Set.range g) he
    have hh : dist (g t) (D i).val < ε := hi
    rw [← hT i] at hh
    have hl : edist (g t) (g (T i)) ≤ ENNReal.ofReal ε := by
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal hh.le
    unfold g at hl
    rw [Lp.edist_toLp_toLp] at hl
    have ht : Bound μ p (fun z => F t z - F (T i) z) ε :=
      ⟨he.le,(hb t).measured.sub (hb _).measured,hl⟩
    exact ⟨i,ht.moment hp⟩
  exact ⟨T,fun t => Nat.find (hc t),
    measurable_find hc (fun i => measurableSet_le (cost_meas hm (T i)) measurable_const),
    fun t => Nat.find_spec (hc t)⟩

end Bound
end Critical.Tangent.Even
