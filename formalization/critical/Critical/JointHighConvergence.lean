import Critical.JointHighReading

/-! Continuity of the reading under a small relative multiplier of
each probe. A bounded rescaled inverse suffices, without any bound
on the unsmoothed effective potential. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 110000


namespace Point.High

private theorem perturb {S T : ℕ → UnitTorusOperator} {u v : ℕ → UnitTorusL2}
    {B a b y : ℝ} (hS : Tendsto S atTop (𝓝 1)) (hT : ∀ᶠ n in atTop, ‖T n‖ ≤ B)
    (hu : Tendsto (fun n => ‖u n‖) atTop (𝓝 a))
    (hv : Tendsto (fun n => ‖v n‖) atTop (𝓝 b))
    (hy : Tendsto (fun n => ⟪u n,T n (v n)⟫_ℝ) atTop (𝓝 y)) :
    Tendsto (fun n => ⟪S n (u n),T n (v n)⟫_ℝ) atTop (𝓝 y) := by
  have hh : Tendsto (fun n => ‖S n - 1‖ * ‖u n‖ * (B*‖v n‖)) atTop (𝓝 0) := by
    simpa only [zero_mul] using ((tendsto_iff_norm_sub_tendsto_zero.mp hS).mul hu).mul (hv.const_mul B)
  refine hy.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hh)
  filter_upwards [hT] with n hn
  rw [dist_comm,dist_eq_norm,← inner_sub_left]
  refine (norm_inner_le_norm (𝕜 := ℝ) _ _).trans ?_
  exact mul_le_mul ((S n - 1).le_opNorm _) (((T n).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg _))) (norm_nonneg _) (by positivity)

private theorem perturb_both {S T : ℕ → UnitTorusOperator} {u v : ℕ → UnitTorusL2}
    {B a b y : ℝ} (hS : Tendsto S atTop (𝓝 1)) (hT : ∀ᶠ n in atTop, ‖T n‖ ≤ B)
    (hu : Tendsto (fun n => ‖u n‖) atTop (𝓝 a))
    (hv : Tendsto (fun n => ‖v n‖) atTop (𝓝 b))
    (hy : Tendsto (fun n => ⟪u n,T n (v n)⟫_ℝ) atTop (𝓝 y)) :
    Tendsto (fun n => ⟪S n (u n),T n (S n (v n))⟫_ℝ) atTop (𝓝 y) := by
  have hh : Tendsto (fun n => ‖S n - 1‖ * ‖u n‖) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_iff_norm_sub_tendsto_zero.mp hS).mul hu
  have hu' : Tendsto (fun n => ‖S n (u n)‖) atTop (𝓝 a) := by
    refine hu.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hh)
    rw [dist_comm]
    exact (dist_norm_norm_le _ _).trans ((dist_eq_norm _ _).trans_le ((S n - 1).le_opNorm _))
  have hs (n : ℕ) (f g : UnitTorusL2) : ⟪f,(T n).adjoint g⟫_ℝ = ⟪g,T n f⟫_ℝ := by
    rw [real_pair,ContinuousLinearMap.adjoint_inner_right,← real_pair,real_inner_comm]
  have ht : ∀ᶠ n in atTop, ‖(T n).adjoint‖ ≤ B := by
    simpa only [ContinuousLinearMap.adjoint.norm_map] using hT
  have hp := perturb hS hT hu hv hy
  have hl := perturb hS ht hv hu' (y := y) (by simp only [hs]; exact hp)
  simpa only [hs] using hl

open Mass Modes

private theorem norm_limit {w : ℕ → ℝ} (hw : ∀ n, 0 < w n)
    (z : ℕ → UnitTorus) {u : ℕ → UnitTorusL2} {v : EuclideanRealL2}
    (hu : ∀ n, unitTorusL2Conjugation (u n) = u n)
    (h : Tendsto (fun n => frame (hw n) (z n) (u n)) atTop (𝓝 v)) :
    Tendsto (fun n => ‖u n‖) atTop (𝓝 ‖v‖) := by
  have he (n) : ‖frame (hw n) (z n) (u n)‖ = ‖u n‖ :=
    @chart_norm_eq (z n) (w n)⁻¹ ⟨inv_pos.mpr (hw n)⟩ (u n) (hu n)
  simpa only [he] using h.norm

variable {w : ℕ → ℝ} {τ : ℝ} {G : ℕ → KineticMatrix}
    {R V : ℕ → UnitTorusOperator} {D : ℝ} {r : Inverse}

def Weak (hw : ∀ n, 0 < w n) (z : ℕ → UnitTorus) (R : ℕ → UnitTorusOperator)
    (r : Inverse) : Prop :=
  ∀ x y, Tendsto (fun n => ⟪x,realize (hw n) (z n) (scaled (w n) (R n)) y⟫_ℝ)
    atTop (𝓝 ⟪x,r y⟫_ℝ)

set_option maxHeartbeats 118000 in
private theorem pairing_limit (hw : ∀ n, 0 < w n) (z : ℕ → UnitTorus)
    (hR : ∀ᶠ n in atTop, ‖scaled (w n) (R n)‖ ≤ D) (hweak : Weak hw z R r)
    {S : ℕ → UnitTorusOperator} {P Q H : ℕ → UnitTorusL2}
    {p q k : EuclideanRealL2}
    (hs : Tendsto S atTop (𝓝 1)) (hP : ∀ n, unitTorusL2Conjugation (P n) = P n)
    (hQ : ∀ n, unitTorusL2Conjugation (Q n) = Q n)
    (hH : ∀ n, unitTorusL2Conjugation (H n) = H n)
    (hp : Tendsto (fun n => frame (hw n) (z n) (P n)) atTop (𝓝 p))
    (hq : Tendsto (fun n => frame (hw n) (z n) (Q n)) atTop (𝓝 q))
    (hk : Tendsto (fun n => frame (hw n) (z n) (H n)) atTop (𝓝 k)) :
    Tendsto (fun n => ⟪S n (P n),scaled (w n) (R n) (S n (Q n))⟫_ℝ -
      ⟪S n (P n),H n⟫_ℝ) atTop (𝓝 (⟪p,r q⟫_ℝ - ⟪p,k⟫_ℝ)) := by
  let A (n : ℕ) := scaled (w n) (R n)
  have np := norm_limit hw z hP hp
  have nq := norm_limit hw z hQ hq
  have nh := norm_limit hw z hH hk
  have hl : Tendsto (fun n => ⟪P n,A n (Q n)⟫_ℝ) atTop (𝓝 ⟪p,r q⟫_ℝ) := by
    have hu : ∀ᶠ n in atTop, ‖realize (hw n) (z n) (A n)‖ ≤ D :=
      hR.mono fun n hn => (realize_le _ _ _).trans hn
    refine (tendsto_rareWeakOperator_moving_inner _ _ hu hweak _ _ _ _ hp hq).congr ?_
    exact fun n => realize_pair (hw n) (z n) (A n) (P n) (Q n) (hP n) (hQ n)
  have ht : Tendsto (fun n => ⟪P n,(1:UnitTorusOperator) (H n)⟫_ℝ) atTop (𝓝 ⟪p,k⟫_ℝ) := by
    refine (hp.inner hk).congr (fun n => ?_)
    letI : Fact (0 < (w n)⁻¹) := ⟨inv_pos.mpr (hw n)⟩
    exact (chart_inner (z n) (w n)⁻¹ (hP n) (H n)).trans (real_pair _ _).symm
  have hu : ∀ᶠ _n : ℕ in atTop, ‖(1:UnitTorusOperator)‖ ≤ 1 :=
    .of_forall fun _ => ContinuousLinearMap.norm_id_le
  have ht' := perturb (T := fun _ => 1) hs hu np nh ht
  have hl' := perturb_both hs hR np nq hl
  exact hl'.sub ht'

set_option maxHeartbeats 130000 in
theorem reading_limit (hw : ∀ n, 0 < w n) (hτ : 0 < τ) (h : Tendsto w atTop (𝓝 0))
    (hG : ∀ n, matrixCube (G n) (1/8)) (hg : Tendsto G atTop (𝓝 1))
    (z : ℕ → UnitTorus) (hR : ∀ᶠ n in atTop, ‖scaled (w n) (R n)‖ ≤ D)
    (hweak : Weak hw z R r)
    (hv : ∀ n, let K := green (matrixHeat (G n) (hG n)) ((w n)^2)
               R n - K = K * V n * K)
    (x y : Coordinates 4) :
    ∃ (p : Probe τ x) (q : Probe τ y), Tendsto (fun n =>
      (w n)^6 * (physicalHeatSmoothedKernel (mul_pos (sq_pos_of_pos (hw n)) hτ) (V n)
        (site (w n) (z n) x,site (w n) (z n) y)).re) atTop (𝓝 (entry p q r)) := by
  obtain ⟨p,hp,_⟩ := probe_limit hw hτ h z x
  obtain ⟨q,hq,hk⟩ := probe_limit hw hτ h z y
  obtain ⟨S,hs,he⟩ := adjust_limit hG hg (fun n => sq_pos_of_pos (hw n))
  let P (n : ℕ) := cutoff (hw n) hτ (site (w n) (z n) x)
  let Q (n : ℕ) := cutoff (hw n) hτ (site (w n) (z n) y)
  let H (n : ℕ) := heat (hw n) hτ (site (w n) (z n) y)
  have hP (n) : unitTorusL2Conjugation (P n) = P n := cutoff_real _ _ _
  have hQ (n) : unitTorusL2Conjugation (Q n) = Q n := cutoff_real _ _ _
  have hH (n) : unitTorusL2Conjugation (H n) = H n := by
    unfold H heat
    rw [unitTorusL2Conjugation_smul,Complex.conj_ofReal,physicalHeatVector_conjugation_eq]
  refine ⟨p,q,?_⟩
  have hh := pairing_limit hw z hR hweak hs hP hQ hH hp hq hk
  unfold entry
  refine hh.congr (fun n => ?_)
  exact (exact_reading (hw n) hτ (he n) (hv n) (site (w n) (z n) x) (site (w n) (z n) y)).symm

end Point.High
end Critical.Shield.Alarm
