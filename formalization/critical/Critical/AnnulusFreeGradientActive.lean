import Critical.AnnulusFreeGradientWeight

noncomputable section
namespace Critical.Shield.Spatial.Fourth
open PAM4D FixedMass MeasureTheory
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
open Method.Vary.Gauge.Room
local instance annFreeGradActiveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "V" => UnitTorusL2
local notation "ν" => (volume : Measure UnitTorus)
variable {u v : V} {x y : UnitTorus} {κ r B : ℝ}

/-- Only the part of the column visible to the insertion on this layer. -/
def ActiveCost (E : Set UnitTorus) (u : V) (x : UnitTorus) (κ r C : ℝ) : Prop :=
  ∃ v : V, (∀ᵐ z ∂ν, z ∈ E → v z = u z) ∧ Cost (weightedColumn κ r x v) C

theorem ActiveCost.mono {E F : Set UnitTorus} (h : ActiveCost E u x κ r B)
    (hF : F ⊆ E) : ActiveCost F u x κ r B := by
  obtain ⟨v,hv,hc⟩ := h
  exact ⟨v,hv.mono fun _ hz h' => hz (hF h'),hc⟩

theorem ActiveCost.of_cost (E : Set UnitTorus) (h : Cost (weightedColumn κ r x u) B) :
    ActiveCost E u x κ r B := ⟨u,.of_forall fun _ _ => rfl,h⟩

theorem active_insertion {E : Set UnitTorus} (hk : 0 ≤ κ) (hr : 0 < r)
    (hu : ActiveCost E u x κ r B) (hv : ActiveCost E v y κ r B)
    (Q : C(UnitTorus,ℝ)) (hq : ∀ z, z ∉ E → Q z = 0) :
    ‖⟪perturbing Q u,v⟫_ℂ‖ ≤
      weightedEnergy κ r x Q * Real.sqrt B * Real.exp (-(2*κ)*(dist x y/r)) := by
  obtain ⟨u',hu',hu''⟩ := hu
  obtain ⟨v',hv',hv''⟩ := hv
  have he : ⟪perturbing Q u,v⟫_ℂ = ⟪perturbing Q u',v'⟫_ℂ := by
    unfold perturbing
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hu',hv',torusMultiplication_coe (extendField Q) u,
      torusMultiplication_coe (extendField Q) u'] with z hz ht h₁ h₂
    rw [h₁,h₂]
    by_cases h : z ∈ E
    · rw [hz h,ht h]
    simp [extendField,hq z h]
  rw [he]
  exact weighted_insertion hk hr hu'' hv'' Q

theorem ActiveCost.of_support {E : Set UnitTorus} (he : MeasurableSet E)
    (hi : IntegrableOn (fun z => ‖weightedColumn κ r x u z‖^4) E ν)
    (hb : (∫ z in E, ‖weightedColumn κ r x u z‖^4 ∂ν) ≤ B) :
    ActiveCost E u x κ r B := by
  let v : V := ((MemLp.indicator he (Lp.memLp u))).toLp _
  have hv : ∀ᵐ z ∂ν, v z = E.indicator (fun z => u z) z :=
    (MemLp.indicator he (Lp.memLp u)).coeFn_toLp
  refine ⟨v,hv.mono fun z hh hz => hh.trans (Set.indicator_of_mem hz _),?_⟩
  have hd : (fun z => ‖weightedColumn κ r x v z‖^4) =ᵐ[ν]
      E.indicator (fun z => ‖weightedColumn κ r x u z‖^4) := by
    filter_upwards [hv,torusMultiplication_coe (radial κ r x) u,
      torusMultiplication_coe (radial κ r x) v] with z hz h₁ h₂
    simp only [Set.indicator,weightedColumn,h₁,h₂,hz]
    by_cases h : z ∈ E <;> simp [h]
  refine ⟨((integrable_indicator_iff he).mpr hi).congr hd.symm,?_⟩
  unfold Method.fourth
  rw [integral_congr_ae hd,integral_indicator he]
  exact hb

end Critical.Shield.Spatial.Fourth
