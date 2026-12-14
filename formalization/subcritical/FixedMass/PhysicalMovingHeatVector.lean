import FixedMass.PhysicalHeatKernelForm
import PAM4D.TorusFreeHeatLaplace

/-! Measurability of physical heat vectors at an evolving positive
time, obtained by composing fixed-time heat with the free semigroup. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical InnerProductSpace

noncomputable section
namespace FixedMass

local instance physicalMovingHeatVectorUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem measurable_physicalHeatVector_moving {S : Type*} [MeasurableSpace S]
    {t : ℝ} (ht : 0 < t) (u : S → ℝ) (hu : Measurable u) (h : ∀ s, t < u s) :
    Measurable (fun z : S × UnitTorus ↦ physicalHeatVector (ht.trans (h z.1)) z.2) := by
  let d (s : S) : Ioi (0 : ℝ) := ⟨u s-t,sub_pos.mpr (h s)⟩
  have hd : Measurable d := (hu.sub_const _).subtype_mk
  have hFree : Continuous (fun w : Ioi (0 : ℝ) ↦ torusFreeHeatPositive 1 w.1) :=
    continuousOn_iff_continuous_restrict.mp torusFreeHeatPositive_continuousOn
  let A (p : S × UnitTorus) := torusFreeHeatPositive 1 (d p.1).1
  have hA : Measurable A := hFree.measurable.comp (hd.comp measurable_fst)
  let y (p : S × UnitTorus) := physicalHeatVector ht p.2
  have hy : Measurable y := (continuous_physicalHeatVector ht).measurable.comp measurable_snd
  have hOp (f : UnitTorusL2) : Measurable (fun p ↦ A p f) :=
    (ContinuousLinearMap.apply ℂ UnitTorusL2 f).measurable.comp hA
  haveI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  have hAy : Measurable (fun p ↦ A p (y p)) := measurable_operator_apply_random A hOp hy
  have hEq (p : S × UnitTorus) : A p (y p) = physicalHeatVector (ht.trans (h p.1)) p.2 := by
    have hd' : 0 < u p.1-t := (d p.1).2
    dsimp only [A,d,y]
    rw [torusFreeHeatPositive,dif_pos hd',physicalHeatVector_add hd' ht]
    have he {v w : ℝ} (hv : 0 < v) (hw : 0 < w) (hvw : v=w) :
        physicalHeatVector hv p.2 = physicalHeatVector hw p.2 := by
      subst w
      rfl
    exact he (add_pos hd' ht) (ht.trans (h p.1)) (sub_add_cancel _ _)
  rwa [funext hEq] at hAy

theorem measurable_physicalHeatKernel_moving {S X : Type*}
    [MeasurableSpace S] [MeasurableSpace X] {t : ℝ} (ht : 0 < t)
    (u : S → ℝ) (hu : Measurable u) (h : ∀ s, t < u s)
    {s : X → S} (hs : Measurable s) {x y : X → UnitTorus}
    (hx : Measurable x) (hy : Measurable y) (V : X → UnitTorusOperator)
    (hV : ∀ f, Measurable (fun z ↦ V z f)) :
    Measurable (fun z ↦ physicalHeatSmoothedKernel (ht.trans (h (s z))) (V z) (x z,y z)) := by
  let a (z : X) : UnitTorusL2 := physicalHeatVector (L := 1) (ht.trans (h (s z))) (x z)
  let b (z : X) : UnitTorusL2 := physicalHeatVector (L := 1) (ht.trans (h (s z))) (y z)
  let v (z : S × UnitTorus) : UnitTorusL2 := physicalHeatVector (L := 1) (ht.trans (h z.1)) z.2
  have hv : Measurable v := measurable_physicalHeatVector_moving ht u hu h
  have ha : Measurable a := by
    change Measurable (v ∘ fun z ↦ (s z,x z))
    exact hv.comp (hs.prodMk hx)
  have hb : Measurable b := by
    change Measurable (v ∘ fun z ↦ (s z,y z))
    exact hv.comp (hs.prodMk hy)
  letI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  have hB := measurable_operator_apply_random V hV hb
  have hInner : Continuous (fun z : UnitTorusL2 × UnitTorusL2 ↦ ⟪z.1,z.2⟫_ℂ) :=
    continuous_fst.inner continuous_snd
  change Measurable (fun z ↦ ⟪a z,V z (b z)⟫_ℂ)
  exact hInner.measurable.comp (ha.prodMk hB)

end FixedMass
