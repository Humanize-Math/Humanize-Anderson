import FixedMass.RareMarkedReplacement
import FixedMass.RareRayleighScales

/-! Actual physical replacement in the later-scale resolvent equation.
The only small term is the scaled later-potential remainder. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass
namespace RareRayleighScales

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000
set_option maxRecDepth 3000

def markedResponse (d : RareRayleighScales) {m α : ℝ} (hm : 0 < m) (hα : 0 ≤ α)
    (U : ℕ → ℕ → UnitTorusOperator) (j n : ℕ) : UnitTorusOperator :=
  let K := cutoffGreen m (d.τ j n) hm (d.hτ₀ j n)
  let S := terminalSmoothing α (d.τ j n) hα (d.hτ₀ j n)
  (1+K*effectivePotential K (U j n))*S

theorem markedResponse_eventually_norm_le (d : RareRayleighScales)
    {m α δ : ℝ} (hm : 0 < m) (hα₀ : 0 < α) (hδ : 0 < δ)
    (U : ℕ → ℕ → UnitTorusOperator)
    (hU : ∀ j n x y, ⟪U j n x,y⟫_ℂ = ⟪x,U j n y⟫_ℂ)
    (hGap : ∀ j n (v : UnitTorusDomain), (δ/d.τ j n)*‖(v : UnitTorusL2)‖^2 ≤
      (⟪(v : UnitTorusL2),screenedOperator m (d.τ j n) hm (d.hτ₀ j n) (U j n) v⟫_ℂ).re) :
    ∀ᶠ p in rareIteratedLimit, ‖d.markedResponse hm hα₀.le U p.1 p.2‖ ≤ (m+1+α⁻¹)/δ := by
  apply Filter.eventually_curry_iff.2
  refine .of_forall fun j => ((d.raw_time_lim j).eventually (gt_mem_nhds zero_lt_one)).mono fun n hn => ?_
  refine (norm_rareMarkedResponse_le_of_scaled_gap hm hα₀ (d.hτ₀ j n) hδ (U j n) (hU j n) (hGap j n)).trans ?_
  refine div_le_div_of_nonneg_right (add_le_add_right (add_le_add_right ?_ 1) _) hδ.le
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hn.le hm.le

set_option maxHeartbeats 850000 in
theorem tendsto_rareMarkedPhysical_replacement (d : RareRayleighScales)
    {m α δ : ℝ} (hm : 0 < m) (hα₀ : 0 < α) (hα₁ : α < 1) (hδ : 0 < δ)
    (b : ℕ → ℝ) (hb : ∀ n, 0 < b n)
    (U Q : ℕ → ℕ → UnitTorusOperator)
    (hU : ∀ j n x y, ⟪U j n x,y⟫_ℂ = ⟪x,U j n y⟫_ℂ)
    (hGap : ∀ j n (v : UnitTorusDomain), (δ/d.τ j n)*‖(v : UnitTorusL2)‖^2 ≤
      (⟪(v : UnitTorusL2),screenedOperator m (d.τ j n) hm (d.hτ₀ j n) (U j n) v⟫_ℂ).re)
    (u : ℕ → UnitTorusDomain) (f : ℕ → UnitTorusL2)
    (hEq : ∀ᶠ p in rareIteratedLimit,
      screenedOperator m (b p.2) hm (hb p.2) (U p.1 p.2-Q p.1 p.2) (u p.2) = f p.2)
    (v : ℕ → EuclideanRealL2) (e : EuclideanRealL2) {B : ℝ} (hB : 0 ≤ B)
    (hV : ∀ n, ‖v n‖ ≤ B)
    (hWeak : ∀ q : EuclideanRealL2, Tendsto (fun n => ⟪q,v n⟫_ℝ) atTop (𝓝 ⟪q,e⟫_ℝ))
    (hTight : ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop,
      (∫ x in (Metric.closedBall 0 R)ᶜ, v n x ^ (2 : ℕ)) < ε ^ 2)
    (hPhysical : ∀ n, @rareTorusRescaling (d.L n) (d.hL₀ n) (u n) = d.restriction n (v n))
    (hErr : Tendsto (fun p : ℕ × ℕ => d.τ p.1 p.2*
      ‖f p.2-freeCorrection m (b p.2) hm (hb p.2) (u p.2)-Q p.1 p.2 (u p.2)‖)
      rareIteratedLimit (𝓝 0)) :
    Tendsto (fun p : ℕ × ℕ => ‖d.restriction p.2 (v p.2) -
      @rareTransportOperator (d.L p.2) (d.hL₀ p.2) (d.markedResponse hm hα₀.le U p.1 p.2)
        (d.restriction p.2 e)‖) rareIteratedLimit (𝓝 0) := by
  have hInv (j n : ℕ) : IsUnit (1 - U j n * cutoffGreen m (d.τ j n) hm (d.hτ₀ j n)) :=
    screenedFactor_isUnit_of_positive_gap hm (d.hτ₀ j n) (div_pos hδ (d.hτ₀ j n)) (U j n) (hU j n) (hGap j n)
  let F (j n : ℕ) := f n-freeCorrection m (b n) hm (hb n) (u n)-Q j n (u n)
  let x (n : ℕ) := d.restriction n e
  let z (j n : ℕ) := @rareTorusCompensatedHeat (d.L n) (d.hL₀ n) α (d.mass m n) (d.s j n) hα₁
    (d.s_pos j n) (d.restriction n (v n))
  let w (n : ℕ) := d.restriction n (v n)
  let Rp (j n : ℕ) := @rareTorusRescaling (d.L n) (d.hL₀ n)
    (screenedInverse m (d.τ j n) hm (d.hτ₀ j n) (U j n) (F j n))
  let W (j n : ℕ) := @rareTransportOperator (d.L n) (d.hL₀ n) (d.markedResponse hm hα₀.le U j n)
  have hW : ∀ᶠ p in rareIteratedLimit, ‖W p.1 p.2‖ ≤ (m+1+α⁻¹)/δ :=
    (d.markedResponse_eventually_norm_le hm hα₀ hδ U hU hGap).mono fun p hp => by
      letI : Fact (0 < d.L p.2) := d.hL₀ p.2
      change ‖rareTransportOperator (d.L p.2) (d.markedResponse hm hα₀.le U p.1 p.2)‖ ≤ _
      rw [rareTransportOperator_norm]
      exact hp
  have hZ : Tendsto (fun p : ℕ × ℕ => ‖z p.1 p.2-x p.2‖) rareIteratedLimit (𝓝 0) :=
    tendsto_rareCenteredCompensated_moving_distance d.L (d.mass m) d.s d.hL₀ d.s_pos
      d.hL (d.mass_lim m) d.η d.hη₀ d.hη d.hs hα₁ v e hB hV hWeak hTight
  have hR : Tendsto (fun p : ℕ × ℕ => ‖Rp p.1 p.2‖) rareIteratedLimit (𝓝 0) := by
    have hLim : Tendsto (fun p : ℕ × ℕ => δ⁻¹*(d.τ p.1 p.2*‖F p.1 p.2‖)) rareIteratedLimit (𝓝 0) :=
      by simpa only [mul_zero] using hErr.const_mul δ⁻¹
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (.of_forall fun p => ?_) hLim
    letI : Fact (0 < d.L p.2) := d.hL₀ p.2
    change ‖rareTorusRescaling (d.L p.2)
      (screenedInverse m (d.τ p.1 p.2) hm (d.hτ₀ p.1 p.2) (U p.1 p.2) (F p.1 p.2))‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    have h := (screenedInverse_of_positive_gap hm (d.hτ₀ p.1 p.2) (div_pos hδ (d.hτ₀ p.1 p.2))
      (U p.1 p.2) (hU p.1 p.2) (hGap p.1 p.2)).2
    exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))).trans_eq
      (by rw [inv_div,div_eq_mul_inv,mul_comm (d.τ p.1 p.2),mul_assoc])
  have hFinite (j n : ℕ)
      (hp : screenedOperator m (b n) hm (hb n) (U j n-Q j n) (u n) = f n) :
      w n = W j n (z j n)+Rp j n := by
    clear hW hZ hR hEq hWeak hTight hV hErr
    letI : Fact (0 < d.L n) := d.hL₀ n
    exact rareRescaled_marked_low_identity_of_later_solution (d.L n) hm hα₀.le hα₁
      (d.hτ₀ j n) (hb n) (U j n) (Q j n) (hInv j n) (u n) (f n) hp (w n) (hPhysical n)
  have hWEq : ∀ᶠ p : ℕ × ℕ in rareIteratedLimit, w p.2 = W p.1 p.2 (z p.1 p.2)+Rp p.1 p.2 :=
    hEq.mono fun p hp => hFinite p.1 p.2 hp
  exact tendsto_rareMarked_replacement_of_error (H := fun n => @PhysicalTorusL2 (d.L n) (d.hL₀ n))
    w x z Rp W hW hWEq hZ hR

end RareRayleighScales
end FixedMass
