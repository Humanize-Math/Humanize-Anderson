import Critical.AnnulusWindowSpace
import Critical.AlarmMassPacking

/-! Spatial partition of Cameron–Martin directions at the observation scale. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Set Filter Metric
open Critical.Tangent.Cylindrical Channel Local
open Critical.Seed Critical.Shield.Alarm.Mass
open scoped NNReal FixedMass InnerProductSpace
local instance crudeCellsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000

variable {n : ℕ} {r κ : ℝ} (b : Seed.Cover r) (j : Fin b.n)
local notation "μ" => (volume : Measure UnitTorus)

private def crudeLinear : Directions n →ₗ[ℝ] Directions n where
  toFun u := (WithLp.equiv 2 _).symm fun i => Local.projection (b.label ⁻¹' {j})
    (b.meas (measurableSet_singleton j)) (u i)
  map_add' u v := by
    ext i : 1
    exact map_add (Local.projection (b.label ⁻¹' {j}) (b.meas (measurableSet_singleton j))) _ _
  map_smul' t v := by
    ext i : 1
    exact map_smul (Local.projection (b.label ⁻¹' {j}) (b.meas (measurableSet_singleton j))) _ _

private theorem crudeLinear_norm (u : Directions n) : ‖crudeLinear b j u‖ ≤ ‖u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  apply Lp.norm_le_norm_of_ae_le
  change ∀ᵐ x ∂μ, ‖Local.cut (b.label ⁻¹' {j}) (b.meas (measurableSet_singleton j)) (u i) x‖ ≤ ‖u i x‖
  filter_upwards [Local.cut_ae (b.label ⁻¹' {j}) (b.meas (measurableSet_singleton j)) (u i)] with x hx
  rw [hx]
  by_cases h : x ∈ b.label ⁻¹' {j}
  · rw [indicator_of_mem h]
  rw [indicator_of_not_mem h,norm_zero]
  exact norm_nonneg _

/-- Restrict every coordinate to the same measurable cell. -/
def crudeCell : Directions n →L[ℝ] Directions n :=
  (crudeLinear b j).mkContinuous 1 fun u => by rw [one_mul]; exact crudeLinear_norm b j u

theorem crudeCell_ae (u : Directions n) (i : Fin n) :
    ⇑(crudeCell b j u i) =ᵐ[μ] (b.label ⁻¹' {j}).indicator (u i) :=
  Local.cut_ae (b.label ⁻¹' {j}) (b.meas (measurableSet_singleton j)) (u i)

theorem crudeCell_norm (u : Directions n) : ‖crudeCell b j u‖ ≤ ‖u‖ :=
  crudeLinear_norm b j u

theorem crudeCell_supported (u : Directions n) (i : Fin n) :
    Supported (crudeCell b j u i) (closedBall (b.center j) r) := by
  filter_upwards [crudeCell_ae b j u i] with x hx h'
  rw [hx,indicator_of_not_mem]
  intro hi
  change b.label x = j at hi
  exact h' (hi ▸ b.near x)

theorem crudeCell_zero (u : Directions n)
    (h : ∀ i, ∀ᵐ x ∂μ, x ∈ closedBall (b.center j) r → u i x = 0) :
    crudeCell b j u = 0 := by
  apply PiLp.ext
  intro i
  apply Lp.ext
  filter_upwards [crudeCell_ae b j u i,h i,Lp.coeFn_zero ℝ 2 μ] with x hx he hz
  change _ = (0:RealTorusL2) x
  rw [hx,hz,Pi.zero_apply]
  by_cases hm : x ∈ b.label ⁻¹' {j}
  · rw [indicator_of_mem hm]
    change b.label x = j at hm
    exact he (hm ▸ b.near x)
  exact indicator_of_not_mem hm _

theorem crudeCell_sum (u : Directions n) : ∑ j, crudeCell b j u = u := by
  classical
  apply PiLp.ext
  intro i
  rw [←coord_apply (∑ j, crudeCell b j u) i,map_sum]
  simp only [coord_apply]
  have hh (s : Finset (Fin b.n)) :
      ⇑(∑ j ∈ s, crudeCell b j u i) =ᵐ[μ] fun x => ∑ j ∈ s, crudeCell b j u i x := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (Lp.coeFn_zero ℝ 2 μ)
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      filter_upwards [Lp.coeFn_add (crudeCell b j u i) (∑ k ∈ s, crudeCell b k u i),ih] with x hx h'
      rw [hx,Pi.add_apply,h',Finset.sum_insert hj]
  apply Lp.ext
  filter_upwards [eventually_all.mpr (fun j => crudeCell_ae b j u i),hh Finset.univ] with x hx he
  rw [he]
  simp [hx,indicator]

theorem crudeCell_weight (hr : 0 < r) (hr' : r ≤ 1) (hk : 0 < κ) (x : UnitTorus) :
    (∑ j, Real.exp (-κ*(dist (b.center j) x/r))) ≤ packing κ := by
  simpa only [dist_comm x] using decay_sum b hr hr' hk x

end Critical.Shield.Method.Vary.Gauge.Room
