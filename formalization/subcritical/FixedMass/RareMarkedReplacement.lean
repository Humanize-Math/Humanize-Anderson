import FixedMass.RareLowFrequency
import FixedMass.RareRayleighLimitPairings

/-! The exact finite comparison with W and the strong iterated
replacement of the moving resolvent response by the marked response. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem screened_marked_low_identity_of_later_solution {m α τ b : ℝ}
    (hm : 0 < m) (hα₀ : 0 ≤ α) (hα : α < 1) (hτ : 0 < τ) (hb : 0 < b) (U B : UnitTorusOperator)
    (hInv : IsUnit (1 - U * cutoffGreen m τ hm hτ)) (u : UnitTorusDomain) (f : UnitTorusL2)
    (hEq : screenedOperator m b hm hb (U-B) u = f) :
    let K := cutoffGreen m τ hm hτ
    let S := terminalSmoothing α τ hα₀ hτ
    let W := (1+K*effectivePotential K U)*S
    let H := rareCompensatedHeat α m τ hα hτ
    (u : UnitTorusL2) = W (H u)+screenedInverse m τ hm hτ U
      (f-freeCorrection m b hm hb u-B u) := by
  intro K S W H
  let V := effectivePotential K U
  let P := massiveHeat m τ hτ
  have hLow := screened_low_identity_of_later_solution hm hτ hb U B hInv u f hEq
  have hSP : S*H = P := terminalSmoothing_mul_rareCompensatedHeat hα₀ hα hτ
  have hW : W*H = P+K*V*P := by
    change (1+K*V)*S*H = _
    rw [mul_assoc,hSP,add_mul,one_mul]
  change (u : UnitTorusL2) = (W*H) u + _
  rw [hW,ContinuousLinearMap.add_apply]
  exact hLow

theorem rareRescaled_marked_low_identity_of_later_solution (L : ℝ) [Fact (0 < L)]
    {m α τ b : ℝ} (hm : 0 < m) (hα₀ : 0 ≤ α) (hα : α < 1)
    (hτ : 0 < τ) (hb : 0 < b) (U B : UnitTorusOperator)
    (hInv : IsUnit (1 - U*cutoffGreen m τ hm hτ)) (u : UnitTorusDomain) (f : UnitTorusL2)
    (hEq : screenedOperator m b hm hb (U-B) u = f) (y : PhysicalTorusL2 L)
    (hy : rareTorusRescaling L (u : UnitTorusL2) = y) :
    let K := cutoffGreen m τ hm hτ
    let W := (1+K*effectivePotential K U)*terminalSmoothing α τ hα₀ hτ
    let H := rareTorusCompensatedHeat (L := L) α (m/L^2) (L^2*τ) hα
      (mul_pos (sq_pos_of_pos (Fact.out : 0 < L)) hτ)
    y = rareTransportOperator L W (H y) + rareTorusRescaling L
      (screenedInverse m τ hm hτ U (f-freeCorrection m b hm hb u-B u)) := by
  intro K W H
  let R := rareCompensatedHeat α m τ hα hτ
  let S := rareTorusRescaling L
  let z := screenedInverse m τ hm hτ U (f-freeCorrection m b hm hb u-B u)
  have h := screened_marked_low_identity_of_later_solution hm hα₀ hα hτ hb U B hInv u f hEq
  change (u : UnitTorusL2) = W (R u)+z at h
  have hScale : rareTransportOperator L R = H := rareTorusCompensatedHeat_rescale L hα hτ
  have hHR : S (R u) = H y := by
    rw [← rareTransportOperator_apply L R]
    rw [hScale,hy]
  calc
    y = S (u : UnitTorusL2) := hy.symm
    _ = S (W (R u))+S z := by simpa only [LinearIsometryEquiv.map_add] using congrArg S h
    _ = _ := by rw [← rareTransportOperator_apply L W,hHR]

theorem tendsto_rareCenteredCompensated_moving_distance
    (L m : ℕ → ℝ) (s : ℕ → ℕ → ℝ)
    (hL₀ : ∀ n, Fact (0 < L n)) (hs₀ : ∀ j n, 0 < s j n)
    (hL : Tendsto L atTop atTop) (hm : Tendsto m atTop (𝓝 0))
    (η : ℕ → ℝ) (hη : ∀ j, 0 < η j)
    (hηLim : Tendsto η atTop (𝓝 0)) (hs : ∀ j, Tendsto (s j) atTop (𝓝 ((η j)^2)))
    {α : ℝ} (hα : α < 1)
    (u : ℕ → EuclideanRealL2) (e : EuclideanRealL2) {B : ℝ} (hB : 0 ≤ B)
    (hU : ∀ n, ‖u n‖ ≤ B)
    (hWeak : ∀ q : EuclideanRealL2, Tendsto (fun n => ⟪q,u n⟫_ℝ) atTop (𝓝 ⟪q,e⟫_ℝ))
    (hTight : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop,
      (∫ x in (Metric.closedBall 0 R)ᶜ, u n x ^ (2 : ℕ)) < ε ^ 2) :
    let x (n : ℕ) := @rareCenteredComplexRestriction (L n) (hL₀ n) e
    let z (j n : ℕ) := @rareTorusCompensatedHeat (L n) (hL₀ n) α (m n) (s j n) hα (hs₀ j n)
        (@rareCenteredComplexRestriction (L n) (hL₀ n) (u n))
    Tendsto (fun p : ℕ × ℕ => ‖z p.1 p.2-x p.2‖) rareIteratedLimit (𝓝 0) := by
  intro x z
  let a (j n : ℕ) := @rareCenteredRealize (L n) (hL₀ n)
    (@rareTorusCompensatedHeat (L n) (hL₀ n) α (m n) (s j n) hα (hs₀ j n)) (u n)
  let b (n : ℕ) := @centeredTorusL2Embedding (L n) (hL₀ n) (@rareCenteredTorusRestriction (L n) (hL₀ n) e)
  let T (j : ℕ) := (1-α)*(η j)^2
  have hT (j : ℕ) : 0 < T j := mul_pos (sub_pos.mpr hα) (sq_pos_of_pos (hη j))
  have hA (j : ℕ) : Tendsto (a j) atTop (𝓝 (rareEuclideanHeatAtTime (T j) e)) := by
    rw [rareEuclideanHeatAtTime,dif_pos (hT j)]
    exact tendsto_rareCenteredCompensatedHeat_of_tight_weak L m (s j) hL₀ (hs₀ j)
      (sq_pos_of_pos (hη j)) hα hL hm (hs j) u e hB hU hWeak hTight
  have hB' : Tendsto b atTop (𝓝 e) := tendsto_centeredTorusL2Embedding_restriction L hL₀ hL e
  have hT₀ : Tendsto T atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] using (hηLim.pow 2).const_mul (1-α)
  have hA₀ : Tendsto (fun j => rareEuclideanHeatAtTime (T j) e) atTop (𝓝 e) :=
    (tendsto_rareEuclideanHeatAtTime_zero e).comp hT₀
  have hA' := tendsto_rareIterated_of_two_limits (a := a) hA hA₀
  have hB'' := tendsto_rareIterated_of_two_limits (a := fun _ n => b n) (b := fun _ => e)
    (fun _ => hB') tendsto_const_nhds
  have h := (hA'.sub hB'').norm
  simp only [sub_self,norm_zero] at h
  refine h.congr' (.of_forall fun p => ?_)
  letI : Fact (0 < L p.2) := hL₀ p.2
  let E := centeredTorusL2Embedding (L p.2)
  let R := rareCenteredTorusRestriction (L p.2)
  let H := rareTorusCompensatedHeat (L := L p.2) α (m p.2) (s p.1 p.2) hα (hs₀ p.1 p.2)
  have hAeq : a p.1 p.2 = E (rareRealOperator H (R (u p.2))) := by
    change E (rareRealOperator H (E.toContinuousLinearMap.adjoint (u p.2))) = _
    rw [← rareCenteredTorusRestriction_eq_adjoint]
  change ‖a p.1 p.2 - b p.2‖ = ‖z p.1 p.2 - x p.2‖
  rw [hAeq]
  change ‖E (rareRealOperator H (R (u p.2)))-E (R e)‖ =
    ‖H (rareTorusComplexify (L p.2) (R (u p.2)))-rareTorusComplexify (L p.2) (R e)‖
  rw [rareTorusCompensatedHeat_complexify hα (hs₀ p.1 p.2),← map_sub,← map_sub,
    E.norm_map,rareTorusComplexify_norm]

theorem tendsto_rareMarked_replacement_of_error
    {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, NormedSpace ℂ (H n)]
    (u x : ∀ n, H n) (z e : ∀ _ n : ℕ, H n) (W : ∀ _ n : ℕ, H n →L[ℂ] H n)
    {C : ℝ} (hW : ∀ᶠ p in rareIteratedLimit, ‖W p.1 p.2‖ ≤ C)
    (hEq : ∀ᶠ p in rareIteratedLimit, u p.2 = W p.1 p.2 (z p.1 p.2)+e p.1 p.2)
    (hZ : Tendsto (fun p : ℕ × ℕ => ‖z p.1 p.2-x p.2‖) rareIteratedLimit (𝓝 0))
    (hE : Tendsto (fun p : ℕ × ℕ => ‖e p.1 p.2‖) rareIteratedLimit (𝓝 0)) :
    Tendsto (fun p : ℕ × ℕ => ‖u p.2-W p.1 p.2 (x p.2)‖) rareIteratedLimit (𝓝 0) := by
  have hLim : Tendsto (fun p : ℕ × ℕ => C*‖z p.1 p.2-x p.2‖+‖e p.1 p.2‖)
      rareIteratedLimit (𝓝 0) := by simpa only [mul_zero,add_zero] using (hZ.const_mul C).add hE
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hLim
  filter_upwards [hW,hEq] with p hp hp'
  rw [hp',add_sub_right_comm,← map_sub]
  refine (norm_add_le _ _).trans (add_le_add_right ((W p.1 p.2).le_opNorm _ |>.trans ?_) _)
  exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)

end FixedMass
