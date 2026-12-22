import Critical.PairSourceRecursion

/-! First-order transport for a zero-mass relative profile with no
reflection symmetry. The weighted Fubini step follows PAM4D.EvenTransport. -/
noncomputable section
namespace Critical.RelativeHeat
open Filter MeasureTheory Set PAM4D
open scoped BigOperators
set_option maxHeartbeats 850000

variable {n : ℕ} {L : ℝ} [Fact (0 < L)]

variable {r R K A : ℝ} {F : Rel (n := n) (L := L) → ℂ}
local notation "X" => Rel (n := n) (L := L)

theorem centered_heat {t : ℝ} (ht : 0 < t)
    {f : X → ℂ} (hf : Integrable f) (hMass : (∫ z, f z) = 0) (x : X) :
    compactRelativeSmoothing4 L t f x =
      ∫ z, ((compactDiagonalProfile4 L t (x-z) : ℂ)-(compactDiagonalProfile4 L t x : ℂ))*f z := by
  let Z := Rel (n := n) (L := L)
  let q (x : Z) := (compactDiagonalProfile4 L t x : ℂ)
  let qsub (z : Z) := q (x - z) * f z
  have hq : Measurable q := Complex.continuous_ofReal.measurable.comp
    (compactDiagonalProfile4_measurable L t)
  obtain ⟨C, hC⟩ := compactDiagonalProfile4_bounded (n := n) L ht
  have hsub : Integrable qsub := by
    apply (hf.norm.const_mul C).mono'
    · exact (hq.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hf.aestronglyMeasurable
    · exact Eventually.of_forall fun z ↦ by
        simpa only [qsub, norm_mul] using mul_le_mul_of_nonneg_right (hC (x - z)) (norm_nonneg _)
  simp_rw [sub_mul]
  rw [integral_sub hsub (hf.const_mul _),integral_const_mul,hMass,mul_zero,sub_zero]
  rfl

theorem centered_weighted {t C : ℝ} (ht : 0 < t)
    {f : Rel (n := n) (L := L) → ℂ} (hf : Integrable f) (hfm : Measurable f)
    (hMass : (∫ z, f z) = 0)
    {w W : Rel (n := n) (L := L) → ℝ} (hw : Measurable w) (hw₀ : ∀ z, 0 ≤ w z)
    {B : ℝ} (hB : ∀ z, w z ≤ B) (hW : Integrable (fun z ↦ W z * ‖f z‖))
    (hDiff : ∀ z, (∫ x, w x * ‖(compactDiagonalProfile4 L t (x - z) : ℂ) - (compactDiagonalProfile4 L t x : ℂ)‖)
      ≤ C * W z) :
    (∫ x, w x * ‖compactRelativeSmoothing4 L t f x‖) ≤
      C * ∫ z, W z * ‖f z‖ := by
  let Z := Rel (n := n) (L := L)
  let q (x : Z) := (compactDiagonalProfile4 L t x : ℂ)
  let d (x z : Z) := q (x - z) - q x
  let g (p : Z × Z) := w p.1 * (‖d p.1 p.2‖ * ‖f p.2‖)
  have hq : Measurable q := Complex.continuous_ofReal.measurable.comp
    (compactDiagonalProfile4_measurable L t)
  have hMeas : Measurable (fun p : Z × Z ↦ d p.1 p.2) :=
    (hq.comp (measurable_fst.sub measurable_snd)).sub (hq.comp measurable_fst)
  have hfa : AEStronglyMeasurable (fun p : Z × Z ↦ f p.2)
      ((volume : Measure Z).prod volume) :=
    (hfm.comp measurable_snd).aestronglyMeasurable
  obtain ⟨K, hK⟩ := compactDiagonalProfile4_bounded (n := n) L ht
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hBd (x z : Z) : ‖d x z‖ ≤ 4 * K := by
    exact (norm_sub_le _ _).trans ((add_le_add (hK _) (hK _)).trans (by linarith only [hK₀]))
  have hI : Integrable g ((volume : Measure Z).prod volume) := by
    have hh : Integrable (fun p : Z × Z ↦ (B * (4 * K)) * ‖f p.2‖)
        ((volume : Measure Z).prod volume) :=
      (integrable_const (1 : ℝ) |>.mul_prod hf.norm |>.const_mul (B * (4 * K))).congr
        (.of_forall fun _ ↦ by simp)
    apply hh.mono' ((hw.comp measurable_fst).aestronglyMeasurable.mul
      (hMeas.norm.aestronglyMeasurable.mul hfa.norm))
    refine .of_forall fun p ↦ ?_
    change ‖g p‖ ≤ _
    rw [Real.norm_of_nonneg (show 0 ≤ g p from mul_nonneg (hw₀ _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
    dsimp [g]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hB _) (hBd _ _) (norm_nonneg _)
      ((hw₀ 0).trans (hB 0))) (norm_nonneg _)
  have hS (x : Z) : w x * ‖compactRelativeSmoothing4 L t f x‖ ≤ ∫ z, g (x, z) := by
    rw [centered_heat ht hf hMass]
    change w x * ‖∫ z : Z, d x z * f z‖ ≤ ∫ z, g (x,z)
    have h := norm_integral_le_integral_norm (μ := (volume : Measure Z)) (fun z ↦ d x z * f z)
    simp only [norm_mul] at h
    rw [show (∫ z, g (x, z)) = w x * ∫ z, ‖d x z‖ * ‖f z‖ by
      exact integral_const_mul (μ := (volume : Measure Z)) (w x) (fun z : Z ↦ ‖d x z‖ * ‖f z‖)]
    exact mul_le_mul_of_nonneg_left h (hw₀ x)
  have hAEM : AEStronglyMeasurable (fun x ↦ w x * ‖compactRelativeSmoothing4 L t f x‖) volume := by
    change AEStronglyMeasurable (fun x : Z ↦ w x * ‖∫ z, q (x - z) * f z‖) volume
    exact hw.aestronglyMeasurable.mul (((hq.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable.mul
      hfa).integral_prod_right').norm
  have hIntegrated := hI.integral_prod_left
  have hSmall : Integrable (fun x ↦ w x * ‖compactRelativeSmoothing4 L t f x‖) :=
    hIntegrated.mono' hAEM (.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hw₀ x) (norm_nonneg _))]; exact hS x)
  calc
    _ ≤ ∫ x, ∫ z, g (x, z) := integral_mono hSmall hIntegrated hS
    _ = ∫ z, (∫ x, w x * ‖d x z‖) * ‖f z‖ := by
      rw [integral_integral_swap hI]
      simp only [g, ← mul_assoc, integral_mul_const]
      rfl
    _ ≤ _ := by
      have h := integral_mono (by
        simpa only [g, ← mul_assoc, integral_mul_const] using hI.integral_prod_right)
        (hW.const_mul C) fun z ↦
          (mul_le_mul_of_nonneg_right (hDiff z) (norm_nonneg (f z))).trans_eq (mul_assoc _ _ _)
      rw [integral_const_mul] at h
      exact h



theorem first_transport (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L r R : ℝ} [Fact (0 < L)], 0 < r → r < R →
      ∀ f : (Fin n → PAMTorus L) → ℂ, Integrable f → Measurable f → (∫ z, f z) = 0 →
      bill R (compactRelativeSmoothing4 L (δ * (R ^ 2 - r ^ 2)) f) ≤ C * (r/R) * bill r f := by
  let P := 8
  obtain ⟨B, hB, hMoment⟩ := compactMixedDiagonalProfile4_weighted_at_scale P
    (show (0 : ℝ) ≤ 4 * δ by positivity)
  let K := B ^ (n + 1)
  let α := 3 * δ / 4
  let A := (16 : ℝ) ^ n * 20 * ((n : ℝ) / α) * Real.exp ((n : ℝ) / α / 2) * K
  let C := 1024*K+256*A
  have hα : 0 < α := by dsimp [α]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro L r R hL hr hrR f hf hfm hMass
  let t := δ * (R ^ 2 - r ^ 2)
  let w := uvScaledExteriorWeight (n := n) (L := L) R P
  let w' := uvScaledExteriorWeight (n := n) (L := L) r P
  let G := compactDiagonalProfile4 (n := n) L t
  have hR := hr.trans hrR
  have ht : 0 < t := by
    dsimp [t]
    exact mul_pos hδ (sub_pos.mpr (pow_lt_pow_left₀ hrR hr.le (by norm_num)))
  have htR : t ≤ δ * R ^ 2 := mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hδ.le
  obtain ⟨hI, hBound⟩ := hMoment (n := n) (L := L) hR ht (show 0 < 4 * t by positivity)
    (by linarith) (by linarith)
  have hBase : (∫ x : Rel (n := n) (L := L), w x * G x) ≤ K := by
    obtain ⟨_, hb⟩ := hMoment (n := n) (L := L) hR ht ht (by linarith) (by linarith)
    simpa only [uvWeightedL1, compactMixedDiagonalProfile4_same, Complex.norm_real,
      Real.norm_of_nonneg (compactDiagonalProfile4_nonneg _ _ _)] using hb
  obtain ⟨D, hD⟩ := exteriorWeight_bounded (n := n) (L := L) r P
  obtain ⟨D', hD'⟩ := exteriorWeight_bounded (n := n) (L := L) R P
  have hWeighted : Integrable (fun z ↦ w' z * ‖f z‖) := by
    apply (hf.norm.const_mul D).mono' ((uvScaledExteriorWeight_continuous r P L).measurable.mul
      hfm.norm).aestronglyMeasurable
    exact .of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (zero_le_one.trans (uvScaledExteriorWeight_one_le hr P z))
        (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hD _) (norm_nonneg _)
  let g (x : Rel (n := n) (L := L)) := (G x : ℂ)
  have hg : Integrable g := (compactDiagonalProfile4_integrable_mass L ht).1.ofReal
  have hk : bill R g ≤ K := by
    simpa only [bill,g,G,w,Complex.norm_real,Real.norm_of_nonneg
      (compactDiagonalProfile4_nonneg _ _ _)] using hBase
  refine centered_weighted ht hf hfm hMass
    (uvScaledExteriorWeight_continuous R P L).measurable
    (fun z ↦ zero_le_one.trans (uvScaledExteriorWeight_one_le hR P z)) hD' hWeighted ?_
  intro z
  change bill R (jump g z) ≤ C*(r/R) * uvScaledExteriorWeight r 8 z
  have hw := zero_le_one.trans (uvScaledExteriorWeight_one_le hr 8 z)
  by_cases hn : R ≤ 2*r
  · have hq : 1/2 ≤ r/R := (le_div_iff₀ hR).mpr (by linarith only [hn])
    have hc : 2*K ≤ C*(r/R) := by
      unfold C
      linarith only [hK,hA,mul_le_mul_of_nonneg_left hq hK,mul_le_mul_of_nonneg_left hq hA]
    exact (jump_coarse hR hg z hk).trans
      (mul_le_mul hc (uvScaledExteriorWeight_scale_le hr hrR.le 8 z)
        (zero_le_one.trans (uvScaledExteriorWeight_one_le hR 8 z)) (by positivity))
  · have hlo : α * R ^ 2 ≤ t := by
      have hsq := pow_le_pow_left₀ hr.le (show r ≤ R/2 by linarith only [hn]) 2
      dsimp [α,t]
      nlinarith only [mul_le_mul_of_nonneg_left hsq hδ.le]
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (R/r) (by norm_num : (1:ℝ) < 2)
    refine (jump_recursive hR hg hK hA hk ?_ m hr hrR.le
      ((div_lt_iff₀ hr).mp hm).le z).trans ?_
    · intro d hd hu u hud
      exact exteriorHeat_small_shift hd hu hα ht hlo (by decide : 2 ≤ 8) u hud hK hI hBound
    · exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity : 0 ≤ 128*A*(r/R)^2)) hw

end Critical.RelativeHeat
