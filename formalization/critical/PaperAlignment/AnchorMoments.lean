import PaperAlignment.AnchorNorm

/-! Continuity and integrability of the actual finite order expression.
Only moments up to the number of entries are needed. -/
noncomputable section
namespace Critical.Tangent.Anchored
open PAM4D FixedMass MeasureTheory Function
open scoped FixedMass BigOperators InnerProductSpace
local instance anchMomentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option Elab.async false
set_option maxHeartbeats 420000

open Filter Topology
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {X : Type} [TopologicalSpace X] {n : ℕ}

theorem pairs_continuous (i : Fin (n+1)) :
    Continuous (fun z : Relative (n+1) => pairs z i) := by
  have hc (j : Fin (2*(n+1)-1+1)) : Continuous (fun z : Relative (n+1) =>
      Fin.cons (α:=fun _ => UnitTorus) 0 z j) := by
    refine Fin.cases ?_ (fun l => ?_) j
    · exact continuous_const
    · exact continuous_apply l
  exact (hc _).prodMk (hc _)

section
local instance partitions : Fintype (Setoid (Fin (n+1))) := diagramPartitionsFintype _
local instance blockFintype (p : Setoid (Fin (n+1))) : Fintype (Quotient p) := Fintype.ofFinite _

theorem finite_moment_continuity [FirstCountableTopology X] (Y : Fin (n+1) → X → Ω → ℂ) {B : Ω → ℝ}
    (hPow : ∀ m : ℕ, m ≤ n+1 → Integrable (fun ω => B ω^m) P)
    (hc : ∀ i ω, Continuous (fun x => Y i x ω))
    (hm : ∀ i x, AEStronglyMeasurable (Y i x) P)
    (hb : ∀ i x ω, ‖Y i x ω‖ ≤ B ω) :
    Continuous (fun x => uvOrderedCumulant P (fun i => Y i x)) := by
  unfold uvOrderedCumulant
  apply continuous_finset_sum
  intro p _
  apply continuous_const.mul
  apply continuous_finset_prod
  intro b _
  let W := UVDependentBlock p b
  have hcard : Fintype.card W ≤ n+1 := by
    simpa only [Fintype.card_fin] using
      (Fintype.card_le_of_injective (fun i : W => i.1) Subtype.val_injective)
  apply continuous_iff_continuousAt.mpr
  intro x
  exact tendsto_integral_filter_of_dominated_convergence (fun ω => B ω ^ Fintype.card W)
    (.of_forall fun y => Finset.aestronglyMeasurable_prod _ fun j _ => hm j.1 y)
    (.of_forall fun y => .of_forall fun ω => by
      simp only [norm_prod]
      exact (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hb j.1 y ω)).trans_eq (by simp [W]; try congr 2))
    (hPow _ hcard) (.of_forall fun ω => (continuous_finset_prod _ (fun j _ => hc j.1 ω)).continuousAt)
end

theorem variation_continuity (V T : Kernel Ω) {B : Ω → ℝ}
    (hPow : ∀ m : ℕ, m ≤ n+1 → Integrable (fun ω => B ω^m) P)
    (hc : ∀ ω, Continuous (fun p => V p ω) ∧ Continuous (fun p => T p ω))
    (hm : ∀ p, AEStronglyMeasurable (V p) P ∧ AEStronglyMeasurable (T p) P)
    (hb : ∀ p ω, ‖V p ω‖ ≤ B ω ∧ ‖T p ω‖ ≤ B ω) :
    Continuous (variation (n:=n) P V T) := by
  unfold variation
  apply continuous_finset_sum
  intro i _
  let Y (j : Fin (n+1)) (z : Relative (n+1)) := update (V ∘ pairs z) i (T (pairs z i)) j
  apply finite_moment_continuity Y hPow
  · intro j ω
    by_cases h : j = i
    · subst j; simp only [Y,update_self]; exact (hc ω).2.comp (pairs_continuous i)
    simp only [Y,update_of_ne h,comp_apply]
    exact (hc ω).1.comp (pairs_continuous j)
  · intro j z
    by_cases h : j = i
    · subst j; simp only [Y,update_self]; exact (hm _).2
    simp only [Y,update_of_ne h,comp_apply]
    exact (hm _).1
  · intro j z ω
    by_cases h : j = i
    · subst j; simp only [Y,update_self]; exact (hb _ ω).2
    simp only [Y,update_of_ne h,comp_apply]
    exact (hb _ ω).1

theorem weighted_integrable {k : ℕ} {f : Relative k → ℂ} (h : Continuous f) (r : ℝ) :
    Integrable (fun z => uvScaledExteriorWeight r 8 z * ‖f z‖) :=
  ((uvScaledExteriorWeight_continuous r 8 1).mul h.norm).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end Critical.Tangent.Anchored
end
