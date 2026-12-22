import Critical.AlarmBlocks
import FixedMass.CoreStripBoxMoments

/-! Localizing the two ends of the kernel on a deterministic partition.
The errors are centered only after all cells have been added. One
independent family covers the interiors. Each strip colour has its own
independent family. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass MeasureTheory ProbabilityTheory Filter
set_option maxHeartbeats 670000

variable {Z I C : Type} [MeasurableSpace Z] {μ : Measure Z}
  [Fintype I] [Fintype C] {J : C → Type} [∀ c, Fintype (J c)]
  {F : Z → ℝ} {M d : ℝ} {k : ℕ}

structure Regional (μ : Measure Z) (F : Z → ℝ) (I : Type) [Fintype I]
    {C : Type} [Fintype C] (J : C → Type) [∀ c, Fintype (J c)] (M d : ℝ) where
  full : I ⊕ Sigma J → Z → ℝ
  part : I ⊕ Sigma J → Z → ℝ
  gap : I ⊕ Sigma J → ℝ
  split : F = fun z => ∑ a, full a z
  measurable : ∀ a, Measurable (full a)
  observed : ∀ a, Measurable (part a)
  interior : iIndepFun (fun i => part (.inl i)) μ
  boundary : ∀ c, iIndepFun (fun j => part (.inr ⟨c,j⟩)) μ
  size : 0 ≤ M
  amplitude : ∀ a z, |part a z| ≤ M/2
  positive : ∀ a, 0 ≤ gap a
  error : ∀ a z, |full a z - part a z| ≤ gap a
  total : 2*(∑ a, gap a) ≤ d

namespace Regional

variable [IsProbabilityMeasure μ]

private theorem int {f : Z → ℝ} {a : ℝ} (h : Measurable f) (b : ∀ z, |f z| ≤ a) :
    Integrable f μ :=
  (integrable_const a).mono' h.aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact b z)

private theorem center_zero {f : Z → ℝ} (hi : Integrable f μ) :
    (∫ z, centeredKernelStatistic μ f z ∂μ) = 0 := by
  unfold centeredKernelStatistic
  rw [integral_sub hi (integrable_const _),integral_const,
    measureReal_univ_eq_one,one_smul,sub_self]

private theorem center_le {f : Z → ℝ} {a : ℝ} (h : ∀ z, |f z| ≤ a) (z : Z) :
    |centeredKernelStatistic μ f z| ≤ 2*a := by
  have he : |∫ z, f z ∂μ| ≤ a := by
    simpa only [Real.norm_eq_abs,measureReal_univ_eq_one,mul_one] using
      norm_integral_le_of_norm_le_const (μ := μ) (f := f)
        (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact h z)
  exact (abs_sub _ _).trans ((add_le_add (h z) he).trans_eq (two_mul a).symm)

variable (d₀ : Regional μ F I J M d)

def remainder (z : Z) := ∑ a, (d₀.full a z - d₀.part a z)

omit [IsProbabilityMeasure μ] in
theorem remainder_measurable : Measurable d₀.remainder :=
  Finset.measurable_sum _ fun a _ => (d₀.measurable a).sub (d₀.observed a)

omit [IsProbabilityMeasure μ] in
theorem remainder_bound (z : Z) : |d₀.remainder z| ≤ ∑ a, d₀.gap a :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => d₀.error a z)

private theorem split_centered (z : Z) :
    centeredKernelStatistic μ F z = (∑ a, centeredKernelStatistic μ (d₀.part a) z) +
      centeredKernelStatistic μ d₀.remainder z := by
  have h : F = (fun z => ∑ a, d₀.part a z) + d₀.remainder := by
    refine d₀.split.trans ?_
    funext w
    simp only [Pi.add_apply,remainder,Finset.sum_sub_distrib]
    abel
  have hi (a) : Integrable (d₀.part a) μ := int (d₀.observed a) (d₀.amplitude a)
  refine (congrArg (fun f => centeredKernelStatistic μ f z) h).trans ?_
  unfold centeredKernelStatistic
  simp only [Pi.add_apply]
  rw [integral_add (integrable_finset_sum Finset.univ (fun a _ => hi a))
    (int d₀.remainder_measurable d₀.remainder_bound),
    integral_finset_sum _ (fun a _ => hi a),Finset.sum_sub_distrib]
  abel

variable (e : Fin (k+1) ≃ C)

private theorem reshuffle (f : Sigma J → ℝ) :
    (∑ i, ∑ j : Fin (Fintype.card (J (e i))),
      f ⟨e i,(Fintype.equivFin (J (e i))).symm j⟩) = ∑ a, f a := by
  rw [Fintype.sum_sigma]
  exact (Finset.sum_congr rfl (fun i _ =>
    (Fintype.equivFin (J (e i))).symm.sum_comp (fun j => f ⟨e i,j⟩))).trans
      (e.sum_comp fun c => ∑ j, f ⟨c,j⟩)

def blocks : Blocks μ k (centeredKernelStatistic μ F) where
  n := Fintype.card I
  l i := Fintype.card (J (e i))
  X i := centeredKernelStatistic μ (d₀.part (.inl ((Fintype.equivFin I).symm i)))
  Y i j := centeredKernelStatistic μ (d₀.part (.inr ⟨e i,(Fintype.equivFin (J (e i))).symm j⟩))
  E := centeredKernelStatistic μ d₀.remainder
  sum := by
    funext z
    rw [d₀.split_centered z,Fintype.sum_sum_type]
    simp only [Pi.add_apply]
    rw [(Fintype.equivFin I).symm.sum_comp
      (fun i => centeredKernelStatistic μ (d₀.part (.inl i)) z),
      reshuffle e (fun j => centeredKernelStatistic μ (d₀.part (.inr j)) z)]
  mx _ := (d₀.observed _).sub measurable_const
  my _ _ := (d₀.observed _).sub measurable_const
  me := d₀.remainder_measurable.sub measurable_const
  ix := (d₀.interior.precomp (Fintype.equivFin I).symm.injective).comp
    (fun i x => x - ∫ z, d₀.part (.inl ((Fintype.equivFin I).symm i)) z ∂μ)
    (fun _ => measurable_id.sub measurable_const)
  iy i := ((d₀.boundary (e i)).precomp (Fintype.equivFin (J (e i))).symm.injective).comp
    (fun j x => x - ∫ z, d₀.part (.inr ⟨e i,(Fintype.equivFin (J (e i))).symm j⟩) z ∂μ)
    (fun _ => measurable_id.sub measurable_const)
  B := M
  d := d
  pos := ⟨d₀.size,(mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun a _ => d₀.positive a)).trans d₀.total⟩
  bx _ z := (center_le (μ := μ) (d₀.amplitude _) z).trans_eq (by ring)
  by' _ _ z := (center_le (μ := μ) (d₀.amplitude _) z).trans_eq (by ring)
  be z := (center_le d₀.remainder_bound z).trans d₀.total
  cx _ := center_zero (int (d₀.observed _) (d₀.amplitude _))
  cy _ _ := center_zero (int (d₀.observed _) (d₀.amplitude _))
  ce := center_zero (int d₀.remainder_measurable d₀.remainder_bound)

theorem strip_control {v : ℝ} (hv : ProbabilityTheory.variance
      (fun z => ∑ j : Sigma J, d₀.full (.inr j) z) μ ≤ v)
    (hv' : (∑ j : Sigma J, ProbabilityTheory.variance (d₀.full (.inr j)) μ) ≤ v) :
    max (ProbabilityTheory.variance (d₀.blocks e).strip μ) (d₀.blocks e).cost ≤
      2*v + 2*d^2 := by
  let X (i : I) := d₀.full (.inl i)
  let Y (j : Sigma J) := d₀.full (.inr j)
  let X' (i : I) := d₀.part (.inl i)
  let Y' (j : Sigma J) := d₀.part (.inr j)
  let u := ∑ j : Sigma J, d₀.gap (.inr j)
  have hp : 0 ≤ u := Finset.sum_nonneg fun _ _ => d₀.positive _
  have hx : 2*u ≤ d := by
    refine le_trans ?_ d₀.total
    rw [Fintype.sum_sum_type]
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => d₀.positive _)) (by norm_num)
  have hd : 8*u^2 ≤ 2*d^2 := by
    nlinarith only [pow_le_pow_left₀ (by positivity) hx 2]
  have h := coreStrip_moments_of_localization (μ := μ) X X' Y Y'
    (fun _ => d₀.measurable _) (fun _ => d₀.observed _)
    (fun _ => d₀.measurable _) (fun _ => d₀.observed _)
    (fun _ => M/2) (fun i => d₀.gap (.inl i)) (fun _ => M/2) (fun j => d₀.gap (.inr j))
    (fun _ => d₀.positive _) (fun _ => d₀.positive _)
    (fun _ => ae_of_all _ (d₀.amplitude _)) (fun _ => ae_of_all _ (d₀.amplitude _))
    (fun _ => ae_of_all _ (d₀.error _)) (fun _ => ae_of_all _ (d₀.error _))
  have hs : (d₀.blocks e).strip = fun z => ∑ j, centeredKernelStatistic μ (Y' j) z :=
    funext fun z => reshuffle e (fun j => centeredKernelStatistic μ (Y' j) z)
  have hc : (d₀.blocks e).cost = ∑ j, ∫ z, (centeredKernelStatistic μ (Y' j) z)^2 ∂μ :=
    reshuffle e (fun j => ∫ z, (centeredKernelStatistic μ (Y' j) z)^2 ∂μ)
  rw [hs,hc]
  exact max_le
    (h.2.1.trans (add_le_add (mul_le_mul_of_nonneg_left hv (by norm_num)) hd))
    (h.2.2.trans (add_le_add (mul_le_mul_of_nonneg_left hv' (by norm_num)) hd))

end Regional
end Critical.Shield.Alarm
