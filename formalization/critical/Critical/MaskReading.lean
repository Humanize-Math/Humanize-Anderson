import Critical.MaskVariational
import Critical.MaskRayleighEnergy
import Critical.MaskMax

/-! No measurable choice of an optimizing vector is needed for
the Dirichlet test. A single dense graph-domain sequence works
at every center, also on the part of the sample space where the
test is evaluated before proving a lower bound. -/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

private theorem dense_sup {X : Type} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) {q : ℕ → X} (hq : DenseRange q) :
    sSup (Set.range f) = ⨆ j, f (q j) := by
  have he (r : ℝ) : r ∈ upperBounds (Set.range f) ↔
      r ∈ upperBounds (Set.range (fun j => f (q j))) := by
    constructor
    · rintro h _ ⟨j,rfl⟩
      exact h (Set.mem_range_self (q j))
    · rintro h _ ⟨x,rfl⟩
      exact hq.induction_on (p := fun y => f y ≤ r) x (isClosed_le hf continuous_const)
        (fun j => h (Set.mem_range_self j))
  by_cases hb : BddAbove (Set.range f)
  · have hb' : BddAbove (Set.range (fun j => f (q j))) :=
      ⟨hb.choose,(he _).mp hb.choose_spec⟩
    exact le_antisymm (csSup_le ⟨_,Set.mem_range_self (q 0)⟩
      ((he _).mpr (isLUB_csSup (Set.range_nonempty _) hb').1))
      (ciSup_le fun j => le_csSup hb (Set.mem_range_self (q j)))
  · have hb' : ¬BddAbove (Set.range (fun j => f (q j))) :=
      fun h => hb ⟨h.choose,(he _).mpr h.choose_spec⟩
    rw [Real.sSup_of_not_bddAbove hb,Real.iSup_of_not_bddAbove hb']

variable {Z : Type} [MeasurableSpace Z] (b : Sample Z)
  (a : RealAxis.HeatSymbol) (t w : ℝ)

theorem Local.measurable (p : UnitTorus → UnitTorusL2) (hp : Measurable p) :
    Measurable (fun z : Z × UnitTorus =>
      reading a (b.A z.1) t (testing w z.2) (p z.2)) := by
  let P := fun _ : ℝ => True
  haveI : Nonempty (Graph.Test w P) := by
    obtain ⟨u,hu,-⟩ := zero a 0 t (testing w 0) 0
    exact (Graph.exists_trial (P := P) hu trivial).nonempty
  obtain ⟨q,hq⟩ := Graph.dense w P
  let F (z : Z × UnitTorus) (f : Graph.Test w P) :=
    trial a (b.A z.1) t (p z.2) (Graph.trial z.2 f)
  have hc (z) : Continuous (F z) :=
    (continuous_const.mul (Complex.continuous_re.comp
      (continuous_const.inner (𝕜 := ℂ) (Graph.continuous_trial w P z.2)))).sub
        (Graph.continuous_level b a t w P z.1 z.2)
  have hm (j : ℕ) : Measurable (fun z => F z (q j)) := by
    letI := separableSpace_unitTorusL2
    have hpair : Continuous (fun z : UnitTorusL2 × UnitTorusL2 => (⟪z.1,z.2⟫_ℂ).re) :=
      Complex.continuous_re.comp (continuous_fst.inner continuous_snd)
    exact (measurable_const.mul (hpair.measurable.comp
      ((hp.comp measurable_snd).prodMk ((Graph.measurable_trial (q j)).comp measurable_snd)))).sub
          (Graph.measurable_level b a t (q j))
  have he (z : Z × UnitTorus) :
      values a (b.A z.1) t (testing w z.2) (p z.2) = Set.range (F z) := by
    ext y
    constructor
    · rintro ⟨u,hu,rfl⟩
      obtain ⟨f,rfl⟩ := Graph.exists_trial (P := P) hu trivial
      exact Set.mem_range_self f
    · rintro ⟨f,rfl⟩
      exact ⟨_,Graph.supported z.2 f,rfl⟩
  have hr (z : Z × UnitTorus) :
      value a (b.A z.1) t (testing w z.2) (p z.2) = ⨆ j, F z (q j) :=
    (congrArg sSup (he z)).trans (dense_sup (hc z) hq)
  simp_rw [reading,hr]
  exact (Measurable.iSup hm).div_const _

end Critical.Shield
