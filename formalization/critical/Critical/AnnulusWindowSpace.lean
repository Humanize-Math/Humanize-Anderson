import Critical.AnnulusShell

/-! Spatial and level restrictions on a finite direct sum of white noise spaces. -/
noncomputable section
namespace Critical.Tangent.Cylindrical.Local
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularWindowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 235000


open Metric
local notation "μ" => (volume : Measure UnitTorus)


open Channel
variable {n : ℕ}



def cut (E : Set UnitTorus) (hE : MeasurableSet E)
    (u : RealTorusL2) : RealTorusL2 :=
  (MemLp.indicator hE (Lp.memLp u)).toLp _

theorem cut_ae (E : Set UnitTorus) (hE : MeasurableSet E) (u : RealTorusL2) :
    ⇑(cut E hE u) =ᵐ[(volume : Measure UnitTorus)] E.indicator u :=
  (MemLp.indicator hE (Lp.memLp u)).coeFn_toLp

private theorem cut_norm (E : Set UnitTorus) (hE : MeasurableSet E) (u : RealTorusL2) :
    ‖cut E hE u‖ ≤ ‖u‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [cut_ae E hE u] with z hz
  by_cases h : z ∈ E <;> simp [hz,h]

private def cutLinear (E : Set UnitTorus) (hE : MeasurableSet E) :
    RealTorusL2 →ₗ[ℝ] RealTorusL2 where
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

def projection (E : Set UnitTorus) (hE : MeasurableSet E) : RealTorusL2 →L[ℝ] RealTorusL2 :=
  (cutLinear E hE).mkContinuous 1 fun u => by rw [one_mul]; exact cut_norm E hE u


theorem supported_iff {E : Set UnitTorus} (h : MeasurableSet E) (u : RealTorusL2) :
    Supported u E ↔ projection E h u = u := by
  constructor
  · intro hv
    apply Lp.ext
    filter_upwards [hv,cut_ae E h u] with z hz ht
    change cut E h u z = _
    rw [ht]
    by_cases hn : z ∈ E
    · exact indicator_of_mem hn _
    · rw [indicator_of_not_mem hn,hz hn]
  · intro he
    change cut E h u = _ at he
    have hh := cut_ae E h u
    rw [he] at hh
    filter_upwards [hh] with z hz
    intro hn
    rw [hz,indicator_of_not_mem hn]

structure Window (n : ℕ) where
  S : Fin n → Set UnitTorus
  measured : ∀ i, MeasurableSet (S i)

namespace Window
variable (w : Window n)

def space : Submodule ℝ (Directions n) where
  carrier := {u | ∀ i, projection (w.S i) (w.measured i) (u i) = u i}
  add_mem' {u v} hu hv i := by
    change projection (w.S i) _ (u i + v i) = u i + v i
    rw [map_add,hu i,hv i]
  smul_mem' c u hu i := by
    change projection (w.S i) _ (c • u i) = c • u i
    rw [map_smul,hu i]
  zero_mem' i := map_zero _

theorem mem {u : Directions n} : u ∈ w.space ↔ ∀ i, Supported (u i) (w.S i) :=
  forall_congr' fun i => (supported_iff (w.measured i) (u i)).symm

theorem closed : IsClosed (w.space : Set (Directions n)) := by
  have he : (w.space : Set (Directions n)) =
      ⋂ i : Fin n, {u | projection (w.S i) (w.measured i) (coord n i u) = coord n i u} := by
    ext u
    simp only [mem_iInter,mem_setOf_eq,coord_apply]
    rfl
  rw [he]
  exact isClosed_iInter fun i => isClosed_eq
    ((projection _ (w.measured i)).continuous.comp (coord n i).continuous) (coord n i).continuous

instance closed_space : CompleteSpace w.space := w.closed.completeSpace_coe

def restrict (u : Directions n) : Directions n :=
  (WithLp.equiv 2 _).symm fun i => cut (w.S i) (w.measured i) (u i)

theorem inside (u : Directions n) : w.restrict u ∈ w.space := by
  apply w.mem.mpr
  intro i
  filter_upwards [cut_ae (w.S i) (w.measured i) (u i)] with z hz
  intro hn
  exact hz.trans (indicator_of_not_mem hn _)

theorem outside (u : Directions n) (i : Fin n) : Supported ((u-w.restrict u) i) (w.S i)ᶜ := by
  filter_upwards [cut_ae (w.S i) (w.measured i) (u i),Lp.coeFn_sub (u i) (w.restrict u i)]
    with z hz ht
  intro hn
  change (u i-w.restrict u i) z = _
  rw [ht,Pi.sub_apply,sub_eq_zero]
  exact (hz.trans (indicator_of_mem (not_not.mp hn) _)).symm

theorem orthogonal (u : Directions n) (v : w.space) :
    ⟪(v:Directions n),u-w.restrict u⟫_ℝ = 0 := by
  rw [PiLp.inner_apply]
  exact Finset.sum_eq_zero fun i _ =>
    separate (w.mem.mp v.property i) (w.outside u i) disjoint_compl_right

end Window
end Critical.Tangent.Cylindrical.Local

