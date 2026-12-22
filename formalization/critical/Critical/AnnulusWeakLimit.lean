import Critical.AnnulusDirections
import Critical.AnnulusInitial

noncomputable section
namespace Critical.Tangent.Cylindrical
open PAM4D FixedMass Critical.Readout TopologicalSpace Set Filter Topology MeasureTheory
open scoped NNReal FixedMass InnerProductSpace ComplexConjugate
local instance annularWeakFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 230000


variable {ι : Type*} {l : Filter ι} [l.NeBot] {K : ℝ} {T : ι → Operator}


def weak (T : ι → Operator) (l : Filter ι) (D : Operator) : Prop :=
  ∀ x y, Tendsto (fun i => ⟪T i x,y⟫_ℂ) l (𝓝 ⟪D x,y⟫_ℂ)

theorem weak.unique {U V : Operator} (h : weak T l U) (g : weak T l V) : U = V := by
  ext x : 1
  apply ext_inner_right ℂ
  intro y
  exact tendsto_nhds_unique (h x y) (g x y)

private theorem weak_vector {x : UnitTorusL2} (hb : ∀ᶠ i in l, ‖T i‖ ≤ K)
    (ht : ∀ y, ∃ d, Tendsto (fun i => ⟪T i x,y⟫_ℂ) l (𝓝 d)) :
    ∃ z, ‖z‖ ≤ K*‖x‖ ∧ ∀ y, Tendsto (fun i => ⟪T i x,y⟫_ℂ) l (𝓝 ⟪z,y⟫_ℂ) := by
  choose L hL using ht
  have hk : 0 ≤ K := by obtain ⟨i,hi⟩ := hb.exists; exact (norm_nonneg _).trans hi
  let A : UnitTorusL2 →ₗ[ℂ] ℂ := {
    toFun := L
    map_add' := fun a b => tendsto_nhds_unique (hL _) (by
      simpa only [inner_add_right] using (hL a).add (hL b))
    map_smul' := fun c a => tendsto_nhds_unique (hL _) (by
      simpa only [inner_smul_right,RingHom.id_apply,smul_eq_mul] using (hL a).const_mul c) }
  have ha (y) : ‖A y‖ ≤ K*‖x‖*‖y‖ := by
    refine le_of_tendsto (hL y).norm ?_
    filter_upwards [hb] with i hi
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (((T i).le_opNorm x).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))) (norm_nonneg _))
  let B := A.mkContinuous (K*‖x‖) ha
  refine ⟨(InnerProductSpace.toDual ℂ UnitTorusL2).symm B,?_,?_⟩
  · rw [LinearIsometryEquiv.norm_map]
    exact LinearMap.mkContinuous_norm_le _ (by positivity) _
  intro y
  rw [InnerProductSpace.toDual_symm_apply]
  exact hL _

theorem weak_exists (hb : ∀ᶠ i in l, ‖T i‖ ≤ K)
    (ht : ∀ x y, ∃ d, Tendsto (fun i => ⟪T i x,y⟫_ℂ) l (𝓝 d)) :
    ∃ D, ‖D‖ ≤ K ∧ weak T l D := by
  choose D hD hd using fun x => weak_vector (x:=x) hb (ht x)
  have hk : 0 ≤ K := by obtain ⟨i,hi⟩ := hb.exists; exact (norm_nonneg _).trans hi
  let A : UnitTorusL2 →ₗ[ℂ] UnitTorusL2 := {
    toFun := D
    map_add' := by
      intro a b
      apply ext_inner_right ℂ
      intro y
      apply tendsto_nhds_unique (hd _ y)
      simpa only [map_add,inner_add_left] using (hd a y).add (hd b y)
    map_smul' := by
      intro c a
      apply ext_inner_right ℂ
      intro y
      apply tendsto_nhds_unique (hd _ y)
      simpa only [map_smul,inner_smul_left,RingHom.id_apply] using (hd a y).const_mul (conj c) }
  exact ⟨A.mkContinuous K hD,LinearMap.mkContinuous_norm_le _ hk _,hd⟩

end Critical.Tangent.Cylindrical
