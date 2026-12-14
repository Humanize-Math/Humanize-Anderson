import FixedMass.RareRayleighNorm
import FixedMass.RareHeatOrder

/-! Identification of the marked norm recovery with the physical
transported resolvent and its compensated heat input. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem rareTransportOperator_norm (L : ℝ) [Fact (0 < L)] (A : UnitTorusOperator) :
    ‖rareTransportOperator L A‖ = ‖A‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A)
    intro f
    obtain ⟨g,rfl⟩ := (rareTorusRescaling L).surjective f
    rw [rareTransportOperator_apply,(rareTorusRescaling L).norm_map,(rareTorusRescaling L).norm_map]
    exact A.le_opNorm g
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro f
    have h := (rareTransportOperator L A).le_opNorm (rareTorusRescaling L f)
    rw [rareTransportOperator_apply,(rareTorusRescaling L).norm_map,(rareTorusRescaling L).norm_map] at h
    exact h

theorem rareTransportOperator_mul (L : ℝ) [Fact (0 < L)] (A Z : UnitTorusOperator) :
    rareTransportOperator L (A*Z) = rareTransportOperator L A * rareTransportOperator L Z := by
  ext f : 1
  obtain ⟨g,rfl⟩ := (rareTorusRescaling L).surjective f
  rw [rareTransportOperator_apply]
  change rareTorusRescaling L (A (Z g)) =
    rareTransportOperator L A (rareTransportOperator L Z (rareTorusRescaling L g))
  rw [rareTransportOperator_apply L Z,rareTransportOperator_apply L A]

theorem rareRealOperator_inner_eq_re {L : ℝ} [Fact (0 < L)] (A : PhysicalTorusOperator L)
    (x y : TorusRealL2 L) :
    ⟪x,rareRealOperator A y⟫_ℝ =
      (⟪rareTorusComplexify L x,A (rareTorusComplexify L y)⟫_ℂ).re := by
  let g := A (rareTorusComplexify L y)
  let v := rareRealOperator A y
  let j := rareTorusComplexify L x
  have hj : ⇑j =ᵐ[(volume : Measure (PAMTorus L))] fun z => (x z : ℂ) :=
    Complex.ofRealCLM.coeFn_compLpL x
  have hv : ⇑v =ᵐ[(volume : Measure (PAMTorus L))] fun z => (g z).re :=
    Complex.reCLM.coeFn_compLpL g
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  have hInt : Integrable (fun z : PAMTorus L => ⟪j z,g z⟫_ℂ) := MeasureTheory.L2.integrable_inner j g
  change (∫ z : PAMTorus L, ⟪x z,v z⟫_ℝ) = (∫ z : PAMTorus L, ⟪j z,g z⟫_ℂ).re
  refine Eq.trans ?_ (integral_re hInt)
  apply integral_congr_ae
  filter_upwards [hj,hv] with z h₁ h₂
  rw [h₁,h₂,RCLike.inner_apply',RCLike.conj_to_real]
  rw [RCLike.inner_apply' (𝕜 := ℂ)]
  change _ = (conj (x z : ℂ) * g z).re
  rw [Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem rareTorusCompensatedHeat_complexify {L : ℝ} [Fact (0 < L)] {α m t : ℝ}
    (hα : α < 1) (ht : 0 < t) (u : TorusRealL2 L) :
    rareTorusCompensatedHeat (L := L) α m t hα ht (rareTorusComplexify L u) =
      rareTorusComplexify L (rareRealOperator (rareTorusCompensatedHeat α m t hα ht) u) := by
  let K := torusFourierHeat (L := L) ((1-α)*t) (mul_nonneg (sub_nonneg.mpr hα.le) ht.le)
  let c := Real.exp (-(t*m))
  change (c : ℂ) • K (rareTorusComplexify L u) =
    rareTorusComplexify L (rareRealOperator ((c : ℂ) • K) u)
  rw [show (c : ℂ) • K = c • K from rfl,map_smul,ContinuousLinearMap.smul_apply,map_smul,
    rareRealOperator_torusFourierHeat]
  exact congrArg (c • ·) (rareTorusHeat_real _ _ u).symm

theorem rareTransport_marked_norm_sq (L : ℝ) [Fact (0 < L)] {m α τ : ℝ} (hm : 0 < m)
    (hα : 0 ≤ α) (hτ : 0 < τ) (U : UnitTorusOperator)
    (hInv : IsUnit (1 - U * cutoffGreen m τ hm hτ))
    (hU : ∀ x y, ⟪U x,y⟫_ℂ = ⟪x,U y⟫_ℂ)
    (e : EuclideanRealL2) :
    let K := cutoffGreen m τ hm hτ
    let S := terminalSmoothing α τ hα hτ
    let W := (1+K*effectivePotential K U)*S
    let J := S*effectiveMarked K U*S
    let x := rareTorusComplexify L (rareCenteredTorusRestriction L e)
    ‖rareTransportOperator L W x‖ ^ (2 : ℕ) = ⟪e,rareCenteredRealize (rareTransportOperator L J) e⟫_ℝ := by
  intro K S W J x
  change ‖rareTransportOperator L W x‖ ^ (2 : ℕ) =
    ⟪e,centeredTorusOperator (rareRealOperator (rareTransportOperator L J)) e⟫_ℝ
  rw [centeredTorusOperator_inner,← rareCenteredTorusRestriction_eq_adjoint L,
    rareRealOperator_inner_eq_re]
  rw [show rareTorusComplexify L (rareCenteredTorusRestriction L e) = x from rfl]
  obtain ⟨v,hv⟩ := (rareTorusRescaling L).surjective x
  rw [← hv,rareTransportOperator_apply,rareTransportOperator_apply,(rareTorusRescaling L).norm_map,
    (rareTorusRescaling L).inner_map_map]
  have h : ⟪W v,W v⟫_ℂ = ⟪v,J v⟫_ℂ := rareMarkedTest_inner hα hm hτ hInv hU v v
  rw [← h]
  exact norm_sq_eq_re_inner (𝕜 := ℂ) _

/-- In the actual periodic rescaling, compensation of the restricted
fixed test approaches that test in the iterated limit. -/
theorem tendsto_rareRayleigh_compensated_input_distance
    (L m : ℕ → ℝ) (s : ℕ → ℕ → ℝ)
    (hL₀ : ∀ n, Fact (0 < L n)) (hs₀ : ∀ j n, 0 < s j n)
    (hL : Tendsto L atTop atTop) (hm : Tendsto m atTop (𝓝 0))
    (η : ℕ → ℝ) (hη : ∀ j, 0 < η j)
    (hηLim : Tendsto η atTop (𝓝 0)) (hs : ∀ j, Tendsto (s j) atTop (𝓝 ((η j)^2)))
    {α : ℝ} (hα : α < 1) (e : EuclideanRealL2) :
    let x (n : ℕ) := @rareTorusComplexify (L n) (hL₀ n) (@rareCenteredTorusRestriction (L n) (hL₀ n) e)
    let z (j n : ℕ) := @rareTorusCompensatedHeat (L n) (hL₀ n) α (m n) (s j n) hα (hs₀ j n) (x n)
    Tendsto (fun p : ℕ × ℕ => ‖z p.1 p.2-x p.2‖) rareIteratedLimit (𝓝 0) := by
  intro x z
  let a (j n : ℕ) := @centeredTorusOperator (L n) (hL₀ n)
    (@rareRealOperator (L n) (hL₀ n) (@rareTorusCompensatedHeat (L n) (hL₀ n) α (m n) (s j n) hα (hs₀ j n))) e
  let b (n : ℕ) := @centeredTorusL2Embedding (L n) (hL₀ n) (@rareCenteredTorusRestriction (L n) (hL₀ n) e)
  let T (j : ℕ) := (1-α)*(η j)^2
  have hT (j : ℕ) : 0 < T j := mul_pos (sub_pos.mpr hα) (sq_pos_of_pos (hη j))
  have hA (j : ℕ) : Tendsto (a j) atTop (𝓝 (rareEuclideanHeatAtTime (T j) e)) := by
    rw [rareEuclideanHeatAtTime,dif_pos (hT j)]
    exact tendsto_rareCenteredCompensatedHeat_strong L m (s j) hL₀ (hs₀ j)
      (sq_pos_of_pos (hη j)) hα hL hm (hs j) e
  have hB : Tendsto b atTop (𝓝 e) := tendsto_centeredTorusL2Embedding_restriction L hL₀ hL e
  have hT₀ : Tendsto T atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] using (hηLim.pow 2).const_mul (1-α)
  have hA₀ : Tendsto (fun j => rareEuclideanHeatAtTime (T j) e) atTop (𝓝 e) :=
    (tendsto_rareEuclideanHeatAtTime_zero e).comp hT₀
  have hA' := tendsto_rareIterated_of_two_limits (a := a) hA hA₀
  have hB' := tendsto_rareIterated_of_two_limits (a := fun _ n => b n) (b := fun _ => e)
    (fun _ => hB) tendsto_const_nhds
  have h := (hA'.sub hB').norm
  simp only [sub_self,norm_zero] at h
  refine h.congr' (.of_forall fun p => ?_)
  letI : Fact (0 < L p.2) := hL₀ p.2
  let F := rareTorusCompensatedHeat (L := L p.2) α (m p.2) (s p.1 p.2) hα (hs₀ p.1 p.2)
  let I := centeredTorusL2Embedding (L p.2)
  let f := rareCenteredTorusRestriction (L p.2) e
  change ‖I (rareRealOperator F (I.toContinuousLinearMap.adjoint e))-I f‖ =
    ‖F (rareTorusComplexify (L p.2) f)-rareTorusComplexify (L p.2) f‖
  rw [← rareCenteredTorusRestriction_eq_adjoint,
    rareTorusCompensatedHeat_complexify hα (hs₀ p.1 p.2),← map_sub,← map_sub,rareTorusComplexify_norm,I.norm_map]

theorem norm_rareMarkedResponse_le_of_scaled_gap {m α τ δ : ℝ} (hm : 0 < m)
    (hα : 0 < α) (hτ : 0 < τ) (hδ : 0 < δ) (U : UnitTorusOperator)
    (hU : ∀ x y, ⟪U x,y⟫_ℂ = ⟪x,U y⟫_ℂ)
    (hGap : ∀ u : UnitTorusDomain, (δ/τ) * ‖(u : UnitTorusL2)‖ ^ 2 ≤
      (⟪(u : UnitTorusL2),screenedOperator m τ hm hτ U u⟫_ℂ).re) :
    let K := cutoffGreen m τ hm hτ
    let S := terminalSmoothing α τ hα.le hτ
    ‖(1+K*effectivePotential K U)*S‖ ≤ (m*τ+1+α⁻¹)/δ := by
  intro K S
  refine (norm_rareMarkedTest_le_of_positive_gap hα hm hτ (div_pos hδ hτ) U hU hGap).trans_eq ?_
  field_simp [hδ.ne',hτ.ne',hα.ne']
  ring

theorem rareTorusCompensatedHeat_norm_le {L : ℝ} [Fact (0 < L)] {α m t : ℝ}
    (hα : α < 1) (hm : 0 ≤ m) (ht : 0 < t) :
    ‖rareTorusCompensatedHeat (L := L) α m t hα ht‖ ≤ 1 := by
  let c := Real.exp (-(t*m))
  have hc : c ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht.le hm))
  let H := torusFourierHeat (L := L) ((1-α)*t) (mul_nonneg (sub_nonneg.mpr hα.le) ht.le)
  have hH : ‖H‖ ≤ 1 := torusFourierHeat_norm_le _ _
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  change ‖(c : ℂ) • H f‖ ≤ 1*‖f‖
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul hc ?_ (norm_nonneg _) zero_le_one
  exact (H.le_opNorm _).trans ((mul_le_mul_of_nonneg_right hH (norm_nonneg _)).trans_eq (one_mul _))

end FixedMass

