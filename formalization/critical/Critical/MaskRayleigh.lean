import Critical.MaskRayleighEnergy

/-!
# Joint measurability of the physical local Rayleigh quotient

A fixed countable dense family in free-source coordinates suffices at
every center. If the admissible test space is empty, the real infimum
has a constant value and needs no auxiliary choice.
-/

noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Screen Set
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {Z : Type*} [MeasurableSpace Z]

namespace Graph
variable {w : ℝ} {P : ℝ → Prop}

/-- Countable reduction for continuous graph-domain minimizations. -/
theorem measurable_inf (F : Z → Test w P → ℝ)
    (hc : ∀ z, Continuous (F z)) (hb : ∀ z, BddBelow (range (F z)))
    (hm : ∀ f, Measurable (fun z => F z f)) :
    Measurable (fun z => ⨅ f, F z f) := by
  classical
  by_cases hn : Nonempty (Test w P)
  · letI := hn
    obtain ⟨q,hq⟩ := dense w P
    have he (z : Z) : (⨅ f, F z f) = ⨅ n, F z (q n) := by
      have hbq : BddBelow (range (F z ∘ q)) := (hb z).mono (range_comp_subset_range _ _)
      apply le_antisymm
      · exact le_ciInf fun n => ciInf_le (hb z) (q n)
      · apply le_ciInf
        intro f
        exact hq.induction_on f (isClosed_Ici.preimage (hc z)) (fun n => ciInf_le hbq n)
    simp_rw [he]
    exact Measurable.iInf (fun n => hm (q n))
  · letI : IsEmpty (Test w P) := not_nonempty_iff.mp hn
    simp only [iInf,Set.range_eq_empty]
    exact measurable_const

/-- Countable reduction for continuous graph-domain maximizations. -/
theorem measurable_sup (F : Z → Test w P → ℝ)
    (hc : ∀ z, Continuous (F z)) (hb : ∀ z, BddAbove (range (F z)))
    (hm : ∀ f, Measurable (fun z => F z f)) :
    Measurable (fun z => ⨆ f, F z f) := by
  classical
  by_cases hn : Nonempty (Test w P)
  · letI := hn
    obtain ⟨q,hq⟩ := dense w P
    have he (z : Z) : (⨆ f, F z f) = ⨆ n, F z (q n) := by
      have hbq : BddAbove (range (F z ∘ q)) := (hb z).mono (range_comp_subset_range _ _)
      apply le_antisymm
      · apply ciSup_le
        intro f
        exact hq.induction_on f (isClosed_Iic.preimage (hc z)) (fun n => le_ciSup hbq n)
      · exact ciSup_le fun n => le_ciSup (hb z) (q n)
    simp_rw [he]
    exact Measurable.iSup (fun n => hm (q n))
  · letI : IsEmpty (Test w P) := not_nonempty_iff.mp hn
    simp only [iSup,Set.range_eq_empty]
    exact measurable_const

abbrev Positive (w : ℝ) := Test w (fun m => 0 < m)

/-- The moving-support definition and the unrestricted infimum over
centered positive-mass tests agree for every form. -/
theorem rayleigh_eq (a : RealAxis.HeatSymbol) (F : Form) (t w : ℝ) (y : UnitTorus) :
    rayleigh a F t (testing w y) =
      ⨅ f : Positive w, t * level a F t (trial y f) / mass (trial y f) := by
  unfold rayleigh iInf
  apply congrArg sInf
  ext s
  constructor
  · rintro ⟨u,hu,hp,rfl⟩
    obtain ⟨f,rfl⟩ := exists_trial (P := fun m => 0 < m) hu hp
    exact ⟨f,rfl⟩
  · rintro ⟨f,rfl⟩
    exact ⟨_,supported y f,mass_test y f,rfl⟩

end Graph

open Graph

/-- The measured local eigenvalue is jointly measurable in the random
sample and the patch center, without a measurable choice of minimizer. -/
theorem rayleigh_measurable (b : Sample Z) (a : RealAxis.HeatSymbol) {t : ℝ} (ht : 0 < t)
    (w : ℝ) : Measurable (fun x : Z × UnitTorus =>
      rayleigh a (form (b.A x.1)) t (testing w x.2)) := by
  let F := fun (x : Z × UnitTorus) (f : Positive w) =>
    t * level a (form (b.A x.1)) t (trial x.2 f) / mass (trial x.2 f)
  simp_rw [rayleigh_eq]
  refine measurable_inf F ?_ ?_ ?_
  · intro x
    exact (continuous_const.mul
      (continuous_level b a t w (fun m => 0 < m) x.1 x.2)).div
      ((continuous_trial w (fun m => 0 < m) x.2).norm.pow 2)
      (fun f => (show 0 < mass (trial x.2 f) from mass_test x.2 f).ne')
  · intro x
    refine ⟨-t * ‖b.V x.1‖,forall_mem_range.mpr ?_⟩
    intro f
    have hp : 0 < mass (trial x.2 f) := mass_test x.2 f
    apply (le_div_iff₀ hp).mpr
    rw [neg_mul,← mul_neg,mul_assoc]
    exact mul_le_mul_of_nonneg_left (Graph.lower b a ht x.1 _) ht.le
  · intro f
    exact (measurable_const.mul (measurable_level b a t f)).div
      (((measurable_trial f).comp measurable_snd).norm.pow_const 2)

end Critical.Shield

