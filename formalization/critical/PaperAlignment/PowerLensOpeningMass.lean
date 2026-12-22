import PaperAlignment.PowerLensContactUnion
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory Filter Set Critical.Tangent.Even
open scoped ENNReal
set_option Elab.async false
set_option maxHeartbeats 1500000

variable {α G : Type} {m : MeasurableSpace α} [m₀ : MeasurableSpace α] [NormedAddCommGroup G]
  {μ : Measure α} [IsProbabilityMeasure μ]
  {A N Q a b c : ℝ} {S : Set α} {Y V : α → G}

theorem opening_conditional (hA : 0 < A) (hs : MeasurableSet S)
    (he : Cloud.SmallConclusion μ m S A N Q) (hy : Measurable[m] (fun z => ‖Y z‖))
    (ha : Bound μ 256 Y a) (hb : Bound μ 512 Y b) :
    Bound μ 256 (S.indicator Y) (A^(-N/256)*a+Real.exp (-Q*A/512)*b) := by
  have ha₀ := ha.pos
  have hb₀ := hb.pos
  refine ⟨by positivity,ha.measured.indicator hs,?_⟩
  have hp := he.2 (256:ℝ≥0∞) (by norm_num) (by norm_num) _
    hy.stronglyMeasurable (by simpa only [Nat.cast_ofNat] using ha.norm.mem)
  norm_num only [ENNReal.toReal_ofNat,show (2:ℝ≥0∞)*256 = 512 by norm_num,
    show (2:ℝ)*256 = 512 by norm_num] at hp
  rw [← eLpNorm_norm]
  simp_rw [norm_indicator_eq_indicator_norm]
  have hi := ha.norm.upper
  have hj := hb.norm.upper
  norm_num only [Nat.cast_ofNat] at hi hj ⊢
  refine hp.trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity)]
  gcongr


theorem opening_mass {d : ℕ} (hA : 2 ≤ A) (hs : MeasurableSet S)
    (he : Cloud.SmallConclusion μ m S A (256*((d:ℝ)+1)) 512)
    (hv : Real.exp (-A) ≤ (A^d)⁻¹/2) :
    (μ.real S)^((1:ℝ)/(128:ℕ)-1/(256:ℕ)) ≤ (A^d)⁻¹ := by
  have ha : 0 < A := by linarith
  have hc : Bound μ 256 (fun _ => (1:ℝ)) 1 := Bound.constant (by simp)
  have hc' : Bound μ 512 (fun _ => (1:ℝ)) 1 := Bound.constant (by simp)
  have hu := (opening_conditional ha hs he measurable_const hc hc').upper
  rw [eLpNorm_indicator_const hs (by positivity) (by simp),enorm_one,one_mul,
    ENNReal.toReal_natCast] at hu
  have h₁ := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
  rw [←ENNReal.toReal_rpow, ENNReal.toReal_ofReal (by positivity)] at h₁
  rw [show (1:ℝ)/(128:ℕ)-1/(256:ℕ) = (1:ℝ)/(256:ℕ) by norm_num]
  unfold Measure.real
  refine h₁.trans ?_
  rw [show -(256*((d:ℝ)+1))/256 = -((↑(d+1):ℝ)) by push_cast; ring,
    Real.rpow_neg ha.le,Real.rpow_natCast,pow_succ,mul_inv,mul_one,mul_one,
    show -(512:ℝ)*A/512 = -A by ring]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (inv_anti₀ (by norm_num : (0:ℝ) < 2) hA) (by positivity)) hv).trans_eq ?_
  ring

theorem opening_events {d v o : ℕ} {F : Set α} {H : ℝ} {ι : Type}
    (I : Finset ι) (T : ι → Set α) (hA : 0 < A) (hH : 0 ≤ H) (hI : (I.card:ℝ) ≤ A^o)
    (hb : Bound (μ.restrict F) 256 V (A^d*H))
    (ht : ∀ i ∈ I, MeasurableSet (T i) ∧
      (μ.real (T i))^((1:ℝ)/(128:ℕ)-1/(256:ℕ)) ≤ (A^(d+(v+o)))⁻¹) :
    Bound ((μ.restrict F).restrict (⋃ i ∈ I, T i)) 128 V ((A^v)⁻¹*H) := by
  have hs : MeasurableSet (⋃ i ∈ I, T i) :=
    MeasurableSet.biUnion I.countable_toSet (fun i hi => (ht i hi).1)
  have hc : Bound (μ.restrict F) 128 ((⋃ i ∈ I, T i).indicator V) ((A^v)⁻¹*H) := by
    refine contact_union I T hA hH hI hb.measured ?_
    intro i hi
    obtain ⟨hm,hk⟩ := ht i hi
    refine ⟨hm,((hb.shorten (by decide : 128 ≤ 256) (by decide) (T i)).indicator hm).mono ?_⟩
    have hu : (μ.restrict F).real (T i) ≤ μ.real (T i) :=
      ENNReal.toReal_mono (measure_ne_top μ _) (Measure.restrict_le_self _)
    refine (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow measureReal_nonneg hu
      (by norm_num : (0:ℝ) ≤ 1/(128:ℕ)-1/(256:ℕ))).trans hk) hb.pos).trans_eq ?_
    rw [pow_add]
    field_simp; ring
  exact ⟨hc.pos,hb.measured.restrict,by
    rw [←eLpNorm_indicator_eq_eLpNorm_restrict hs]; exact hc.upper⟩

end Critical.Shield.Method.Vary.Gauge.Board
end
