import Critical.LayerRun

/-! Spatial Bernoulli masks for the clipped insertion layers.
Only the real amplitude is continuous. The labels can jump across
cell boundaries, so selection is made on L² by a measurable indicator. -/
noncomputable section
namespace Critical.Seed
open PAM4D FixedMass MeasureTheory
open scoped FixedMass InnerProductSpace ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000

structure CellsData (Z : Type*) [MeasurableSpace Z] (n : ℕ) where
  label : UnitTorus → Fin n
  label_meas : Measurable label
  m : Z → C(UnitTorus, ℝ)
  m_meas : @Measurable _ _ _ (borel _) m
  range : ∀ ω z, m ω z ∈ Set.Icc (0:ℝ) 1

namespace CellsData

private def cut (E : Set UnitTorus) (hE : MeasurableSet E)
    (u : UnitTorusL2) : UnitTorusL2 :=
  (MemLp.indicator hE (Lp.memLp u)).toLp _

private theorem cut_ae (E : Set UnitTorus) (hE : MeasurableSet E) (u : UnitTorusL2) :
    ⇑(cut E hE u) =ᵐ[(volume : Measure UnitTorus)] E.indicator u :=
  (MemLp.indicator hE (Lp.memLp u)).coeFn_toLp

private theorem cut_norm (E : Set UnitTorus) (hE : MeasurableSet E) (u : UnitTorusL2) :
    ‖cut E hE u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [cut_ae E hE u] with z hz
  by_cases h : z ∈ E <;> simp [hz,h]

private def cutLinear (E : Set UnitTorus) (hE : MeasurableSet E) :
    UnitTorusL2 →ₗ[ℂ] UnitTorusL2 where
  toFun := cut E hE
  map_add' u v := by
    apply Lp.ext
    filter_upwards [cut_ae E hE (u+v),cut_ae E hE u,cut_ae E hE v,
      Lp.coeFn_add u v,Lp.coeFn_add (cut E hE u) (cut E hE v)]
      with z h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₅,Pi.add_apply,h₂,h₃]
    by_cases hz : z ∈ E
    · rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz,Set.indicator_of_mem hz,h₄,Pi.add_apply]
    · rw [Set.indicator_of_not_mem hz,Set.indicator_of_not_mem hz,Set.indicator_of_not_mem hz,
        add_zero]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [cut_ae E hE (c • u),cut_ae E hE u,
      Lp.coeFn_smul c u,Lp.coeFn_smul c (cut E hE u)] with z h₁ h₂ h₃ h₄
    by_cases hz : z ∈ E <;> simp [h₁,h₂,h₃,h₄,hz]

private def projection (E : Set UnitTorus) (hE : MeasurableSet E) : UnitTorusOperator :=
  (cutLinear E hE).mkContinuous 1 fun u => by rw [one_mul]; exact cut_norm E hE u

private theorem mul_ae (m : C(UnitTorus, ℝ)) (u : UnitTorusL2) :
    ∀ᵐ z ∂(volume : Measure UnitTorus),
      (Screen.multiplication m u) z = (m z : ℂ) * u z :=
  torusMultiplication_coe
    ⟨fun z => (m z : ℂ),Complex.continuous_ofReal.comp m.continuous⟩ u

private theorem restrict_inner (E : Set UnitTorus) (hE : MeasurableSet E)
    (m : C(UnitTorus, ℝ)) (u : UnitTorusL2) :
    ⟪u,Screen.multiplication m (cut E hE u)⟫_ℂ =
      ⟪cut E hE u,Screen.multiplication m (cut E hE u)⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [cut_ae E hE u,mul_ae m (cut E hE u)] with z hz hm
  by_cases hs : z ∈ E <;> simp [hm,hz,hs]

private theorem continuous_mul : Continuous Screen.multiplication := by
  let c : C(ℝ,ℂ) := ⟨Complex.ofReal,Complex.continuous_ofReal⟩
  have hc : Continuous (fun m : C(UnitTorus, ℝ) => c.comp m) := ContinuousMap.continuous_postcomp c
  exact torusMultiplicationCLM.continuous.comp hc

variable {Z : Type*} [MeasurableSpace Z] {n : ℕ} (b : CellsData Z n)

/-- Region selected by the Bernoulli variables. -/
def region (x : Cells.Mask n) : Set UnitTorus := {z | x (b.label z) = true}

theorem measurable_region (x : Cells.Mask n) : MeasurableSet (b.region x) :=
  ((Set.to_countable {i : Fin n | x i = true}).measurableSet).preimage b.label_meas

def K (x : Cells.Mask n) (ω : Z) : UnitTorusOperator :=
  Screen.multiplication (b.m ω) * projection (b.region x) (b.measurable_region x)

theorem apply_ae (x : Cells.Mask n) (ω : Z) (u : UnitTorusL2) :
    ∀ᵐ z ∂(volume : Measure UnitTorus), b.K x ω u z =
      if x (b.label z) then (b.m ω z : ℂ) * u z else 0 := by
  let E := b.region x
  have hE := b.measurable_region x
  filter_upwards [cut_ae E hE u,mul_ae (b.m ω) (cut E hE u)] with z hz hm
  change Screen.multiplication (b.m ω) (cut E hE u) z = _
  rw [hm,hz]
  by_cases hs : x (b.label z) = true
  · rw [Set.indicator_of_mem (show z ∈ E from hs),if_pos hs]
  · rw [Set.indicator_of_not_mem (show z ∉ E from hs),mul_zero,if_neg hs]

theorem mask (x : Cells.Mask n) (ω : Z) : Screen.Mask (b.K x ω) := by
  have h := Screen.multiplication_mask (b.m ω) (b.range ω)
  have he (u : UnitTorusL2) :
      ⟪u,b.K x ω u⟫_ℂ = ⟪cut (b.region x) (b.measurable_region x) u,
        Screen.multiplication (b.m ω) (cut (b.region x) (b.measurable_region x) u)⟫_ℂ :=
    restrict_inner _ _ _ _
  constructor
  · intro u
    rw [he]
    exact h.real _
  · intro u
    rw [he]
    exact h.nonneg _
  · intro u
    rw [he]
    exact (h.upper _).trans (pow_le_pow_left₀ (norm_nonneg _) (cut_norm _ _ _) _)

theorem meas (x : Cells.Mask n) (u : UnitTorusL2) :
    Measurable (fun ω => b.K x ω u) := by
  letI : MeasurableSpace C(UnitTorus, ℝ) := borel _
  letI : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
  have hc : Continuous (fun m => Screen.multiplication m
      (projection (b.region x) (b.measurable_region x) u)) :=
    continuous_mul.clm_apply continuous_const
  exact hc.measurable.comp b.m_meas

theorem empty (ω : Z) : b.K (fun _ => false) ω = 0 := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  have he : ⇑(0 : UnitTorusL2) =ᵐ[(volume : Measure UnitTorus)] 0 := Lp.coeFn_zero ℂ 2 volume
  filter_upwards [b.apply_ae (fun _ => false) ω u,he] with z hz he'
  change b.K (fun _ => false) ω u z = (0 : UnitTorusL2) z
  simp [hz,he']

theorem full (ω : Z) :
    b.K (fun _ => true) ω = Screen.multiplication (b.m ω) := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [b.apply_ae (fun _ => true) ω u,mul_ae (b.m ω) u] with z hz hm
  simp [hz,hm]

/-- Mask choices can differ arbitrarily where the amplitude vanishes. -/
theorem agree (x y : Cells.Mask n) (ω : Z)
    (h : ∀ z, b.m ω z ≠ 0 → x (b.label z) = y (b.label z)) :
    b.K x ω = b.K y ω := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [b.apply_ae x ω u,b.apply_ae y ω u] with z hx hy
  rw [hx,hy]
  by_cases hz : b.m ω z = 0
  · simp [hz]
  · rw [h z hz]

theorem inactive (i : Fin n) (x : Cells.Mask n) (ω : Z)
    (hz : ∀ z, b.label z = i → b.m ω z = 0) :
    b.K (Function.update x i true) ω = b.K (Function.update x i false) ω := by
  apply b.agree
  intro z hm
  have h : b.label z ≠ i := fun hi => hm (hz z hi)
  rw [Function.update_of_ne h,Function.update_of_ne h]

theorem toggle (i : Fin n) (x : Cells.Mask n) (ω : Z)
    (hz : ∀ z, b.label z = i → b.m ω z = 0) :
    b.K (Cells.toggle i x) ω = b.K x ω := by
  apply b.agree
  intro z hm
  have h : b.label z ≠ i := fun hi => hm (hz z hi)
  rw [Cells.toggle,Function.update_of_ne h]

end CellsData
end Critical.Seed

