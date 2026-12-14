import PAM4D.TaggedThirdRawDuhamelBounded

/-! The exact finite sum of the principal third-profile Duhamel equations. -/

open Function MeasureTheory Finset Set
open scoped BigOperators Classical Interval

noncomputable section
namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L
local notation "Z" => (Fin 5 → T)
local notation "W" => (Fin 6 → T)

theorem wilsonExteriorHeatTransport_add_continuous4 {I : Type} [Fintype I] {s : ℝ} (hs : 0 < s)
    {F G : (I → T) → ℂ} (hF : Continuous F) (hG : Continuous G) (z : I → T) :
    wilsonExteriorHeatTransport s (F+G) z = wilsonExteriorHeatTransport s F z+wilsonExteriorHeatTransport s G z := by
  let k := wilsonExteriorHeatKernel s z
  have hK : Continuous k := continuous_finset_prod _ (fun j _ => Complex.continuous_ofReal.comp
    ((uvCompactTorusHeat4_continuous hs).comp (continuous_const.sub (continuous_apply j))))
  have hI {q : (I → T) → ℂ} (hq : Continuous q) : Integrable (fun x => k x*q x) :=
    (hK.mul hq).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold wilsonExteriorHeatTransport
  simp_rw [Pi.add_apply,mul_add]
  exact integral_add (hI hF) (hI hG)

set_option maxHeartbeats 1300000 in
/-- The finite principal profile, with a different physical daughter
mass product at each retained placement, solves the common moving-radius
Duhamel equation exactly. -/
theorem taggedThirdPrincipal4_sum_duhamel {I : Type} (S : Finset I) {ε δ t : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (ht : 0 < t)
    (q : I → Fin 3) (flip : I → Bool) (a da : I → ℝ → ℂ)
    (hD : ∀ j ∈ S, ∀ v ∈ Icc 0 t, HasDerivAt (a j) (da j v) v)
    {C : ℝ} (hC : 0 ≤ C) (hB : ∀ j ∈ S, ∀ v ∈ Icc 0 t, ‖da j v‖ ≤ C) :
    let s (v : ℝ) := taggedHeatClock ε v
    let R (j : I) (v : ℝ) := compactRelativeMeasureSmoothing4 L (δ*s v)
      (taggedFreeThirdRaw4 (s v) (q j) (flip j)) (fun _ => 1)
    let dR (j : I) (v : ℝ) := compactRelativeMeasureSmoothing4 L (δ*s v)
      (taggedFreeThirdRawDerivative4 (s v) (q j) (flip j)) (fun _ => 1)
    let F (v : ℝ) (z : Z) := ∑ j ∈ S, a j v*R j v z
    let D (v : ℝ) (z : Z) := ∑ j ∈ S, (da j v*R j v z+a j v*dR j v z)
    let A (v : ℝ) := δ*(s t-s v)
    ∀ x : W, IntegrableOn (fun v => wilsonExteriorHeatTransport (A v) (wilsonRelativeLift (D v)) x) (Ioo 0 t) ∧
      wilsonRelativeLift (F t) x =
        wilsonExteriorHeatTransport (A 0) (wilsonRelativeLift (F 0)) x +
        ∫ v in Ioo 0 t, wilsonExteriorHeatTransport (A v) (wilsonRelativeLift (D v)) x := by
  intro s R dR F D A x
  have hs₀ (v : ℝ) : 0 < s v := taggedHeatClock_pos hε v
  have hA (v : ℝ) (hv : v < t) : 0 < A v := by
    exact mul_pos hδ (sub_pos.mpr (mul_lt_mul_of_pos_left
      (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hv (by norm_num))) (sq_pos_of_pos hε)))
  have hReg (j : I) (v : ℝ) : Continuous (R j v) ∧ Continuous (dR j v) :=
    show _ from by
      let μ := taggedFreeThirdRaw4 (L := L) (s v) (q j) (flip j)
      let ν := taggedFreeThirdRawDerivative4 (L := L) (s v) (q j) (flip j)
      letI : IsFiniteMeasure μ := taggedFreeThirdRaw4_isFiniteMeasure (s v) (q j) (flip j)
      letI : IsFiniteMeasure ν := taggedFreeThirdRawDerivative4_isFiniteMeasure (hs₀ v) (q j) (flip j)
      have h := mul_pos hδ (hs₀ v)
      exact ⟨compactRelativeMeasureSmoothing4_continuous_constant h μ,
        compactRelativeMeasureSmoothing4_continuous_constant h ν⟩
  let k (v : ℝ) (f : Z → ℂ) := wilsonExteriorHeatTransport (A v) (wilsonRelativeLift f) x
  let Y (j : I) (v : ℝ) := da j v*k v (R j v)+a j v*k v (dR j v)
  have hY (v : ℝ) (hv : v < t) : k v (D v) = ∑ j ∈ S, Y j v := by
    unfold D k
    rw [show wilsonRelativeLift (fun z => ∑ j ∈ S, (da j v*R j v z+a j v*dR j v z)) =
      (fun z : W => ∑ j ∈ S, (da j v*wilsonRelativeLift (R j v) z+a j v*wilsonRelativeLift (dR j v) z)) from rfl]
    rw [wilsonExteriorHeatTransport_sum S (hA v hv)]
    · apply Finset.sum_congr rfl
      intro j _
      change wilsonExteriorHeatTransport (A v) ((fun z => da j v*wilsonRelativeLift (R j v) z)+
        (fun z => a j v*wilsonRelativeLift (dR j v) z)) x = _
      rw [wilsonExteriorHeatTransport_add_continuous4 (hA v hv)
        (continuous_const.mul (wilsonRelativeLift_continuous (hReg j v).1))
        (continuous_const.mul (wilsonRelativeLift_continuous (hReg j v).2)),
        wilsonExteriorHeatTransport_const_mul,wilsonExteriorHeatTransport_const_mul]
    · intro j _
      exact (continuous_const.mul (wilsonRelativeLift_continuous (hReg j v).1)).add
        (continuous_const.mul (wilsonRelativeLift_continuous (hReg j v).2))
  have hF (v : ℝ) (hv : v < t) : k v (F v) = ∑ j ∈ S, a j v*k v (R j v) := by
    unfold F k
    rw [show wilsonRelativeLift (fun z => ∑ j ∈ S, a j v*R j v z) =
      (fun z : W => ∑ j ∈ S, a j v*wilsonRelativeLift (R j v) z) from rfl,
      wilsonExteriorHeatTransport_sum S (hA v hv)]
    · exact Finset.sum_congr rfl fun j _ => wilsonExteriorHeatTransport_const_mul (A v) (a j v) _ x
    · exact fun j _ => continuous_const.mul (wilsonRelativeLift_continuous (hReg j v).1)
  have hI (j : I) (hj : j ∈ S) : IntegrableOn (Y j) (Ioo 0 t) := by
    let z : Z := fun i => x i.succ-x 0
    let Z' (v : ℝ) := da j v*compactRelativeMeasureSmoothing4 L (δ*s t) (taggedFreeThirdRaw4 (s v) (q j) (flip j)) (fun _ => 1) z +
      a j v*compactRelativeMeasureSmoothing4 L (δ*s t) (taggedFreeThirdRawDerivative4 (s v) (q j) (flip j)) (fun _ => 1) z
    have h := taggedFreeThirdPlacement4_fixed_derivative_integrable hε hδ ht.le (q j) (flip j) (a j) (da j) (hD j hj) hC (hB j hj) z
    have hI' : IntegrableOn Z' (Ioo 0 t) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp h).mono_set Ioo_subset_Ioc_self
    refine hI'.congr_fun (fun v hv => ?_) measurableSet_Ioo
    let μ := taggedFreeThirdRaw4 (L := L) (s v) (q j) (flip j)
    let ν := taggedFreeThirdRawDerivative4 (L := L) (s v) (q j) (flip j)
    letI : IsFiniteMeasure μ := taggedFreeThirdRaw4_isFiniteMeasure (s v) (q j) (flip j)
    letI : IsFiniteMeasure ν := taggedFreeThirdRawDerivative4_isFiniteMeasure (hs₀ v) (q j) (flip j)
    have hτ : 0 < δ*s v := mul_pos hδ (hs₀ v)
    have hSame : A v+δ*s v = δ*s t := by unfold A; ring
    have hT' (μ : Measure Z) [IsFiniteMeasure μ] :
        k v (compactRelativeMeasureSmoothing4 L (δ*s v) μ (fun _ => 1)) =
          compactRelativeMeasureSmoothing4 L (δ*s t) μ (fun _ => 1) z := by
      have hM := compactRelativeMeasureSmoothing4_measurable (δ*s v) μ
        (measurable_const : Measurable (fun _ : Z => (1:ℂ)))
      obtain ⟨B,hBound⟩ := compactRelativeMeasureSmoothing4_bounded hτ μ (integrable_const (1:ℂ))
      unfold k
      rw [congrFun (wilsonExteriorHeatTransport_relativeLift (hA v hv.2) hM hBound) x,
        wilsonRelativeLift,compactRelativeMeasureSmoothing4_transport (hA v hv.2) hτ μ (integrable_const (1:ℂ)), hSame]
    exact (congrArg₂ (· + ·) (congrArg (da j v * ·) (hT' μ)) (congrArg (a j v * ·) (hT' ν))).symm
  have hIS : IntegrableOn (fun v => ∑ j ∈ S, Y j v) (Ioo 0 t) := integrable_finset_sum _ hI
  refine ⟨hIS.congr_fun (fun v hv => (hY v hv.2).symm) measurableSet_Ioo,?_⟩
  change (∑ j ∈ S, a j t*wilsonRelativeLift (R j t) x) = k 0 (F 0)+∫ v in Ioo 0 t, k v (D v)
  rw [hF 0 ht,show (∫ v in Ioo 0 t, k v (D v)) = ∫ v in Ioo 0 t, ∑ j ∈ S, Y j v from
    setIntegral_congr_fun measurableSet_Ioo (fun v hv => hY v hv.2),integral_finset_sum _ hI,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j hj =>
    taggedFreeThirdPlacement4_complete_duhamel_of_derivative_bound hε hδ ht (q j) (flip j)
      (a j) (da j) (hD j hj) hC (hB j hj) x

end PAM4D
