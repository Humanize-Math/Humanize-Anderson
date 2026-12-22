import Critical.AnnulusOrbitLaw

noncomputable section
namespace Critical.Tangent.Cylindrical.Gauss
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal InnerProductSpace
set_option maxHeartbeats 230000

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (d : Gauss P H) {ι : Type}

private theorem read_mixed {u v w : H} (ho : ‖w‖^2 = ‖u‖^2+‖v‖^2) :
    P.map (d.read w) = (P.prod P).map (fun p => d.read u p.1 + d.read v p.2) := by
  have hm : Measurable (fun p : Ω × Ω => d.read u p.1 + d.read v p.2) := ((d.measurable u).comp measurable_fst).add ((d.measurable v).comp measurable_snd)
  apply Measure.ext_of_charFun
  funext t
  rw [← testedCharacteristic_eq_charFun (d.measurable _),
    ← testedCharacteristic_eq_charFun hm,d.char]
  let a (x : Ω) : ℂ := Complex.exp ((↑(t*d.read u x) : ℂ)*Complex.I)
  let b (y : Ω) : ℂ := Complex.exp ((↑(t*d.read v y) : ℂ)*Complex.I)
  have he (p : Ω × Ω) :
      Complex.exp ((↑(t*(d.read u p.1 + d.read v p.2)) : ℂ)*Complex.I) = a p.1*b p.2 := by
    simp only [mul_add,Complex.ofReal_add,add_mul,Complex.exp_add,a,b]
  change _ = ∫ p, Complex.exp ((↑(t*(d.read u p.1 + d.read v p.2)) : ℂ)*Complex.I) ∂P.prod P
  simp_rw [he]
  rw [integral_prod_mul]
  change _ = testedCharacteristic P (d.read u) t * testedCharacteristic P (d.read v) t
  rw [d.char,d.char,ho]
  unfold centeredGaussianChar
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring


private theorem scalar_family [Fintype ι] (ℓ : (ι → ℝ) →L[ℝ] ℝ) :
    ∃ c : ι → ℝ, ∀ x : ι → ℝ, ℓ x = ∑ i, c i * x i := by
  classical
  refine ⟨fun i => ℓ (Pi.single i 1),fun x => ?_⟩
  have he : x = ∑ i, x i • (Pi.single i 1 : ι → ℝ) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  simpa only [map_sum,map_smul,smul_eq_mul,mul_comm] using congrArg ℓ he



variable (A B : H →ₗ[ℝ] H) (ho : ∀ u, ‖u‖^2 = ‖A u‖^2 + ‖B u‖^2)
  (Q : Ω × Ω → H → ℝ) (hm : Measurable Q)
  (hQ : ∀ u, ∀ᵐ z ∂P.prod P, Q z u = d.read (A u) z.1 + d.read (B u) z.2)

include ho hm hQ

private theorem finite_mixed [Fintype ι] (g : ι → H) :
    (P.prod P).map (fun z i => Q z (g i)) = P.map (d.array g) := by
  refine law_of_dual fun ℓ => ?_
  have h : Measurable (fun z i => Q z (g i)) :=
    measurable_pi_lambda _ fun i => (measurable_pi_apply _).comp hm
  rw [Measure.map_map ℓ.continuous.measurable h,
      Measure.map_map ℓ.continuous.measurable (d.array_measurable _)]
  obtain ⟨c,hc⟩ := scalar_family ℓ
  let x := ∑ i, c i • g i
  have he := d.read_mixed (ho x)
  refine Eq.trans ?_ (he.symm.trans ?_)
  · apply Measure.map_congr
    have hu : ∀ᵐ z ∂P.prod P, ∀ i, Q z (g i) =
        d.read (A (g i)) z.1 + d.read (B (g i)) z.2 := ae_all_iff.mpr fun i => hQ (g i)
    filter_upwards [hu,Measure.quasiMeasurePreserving_fst.ae
      (d.finite_sum Finset.univ c (A ∘ g)), Measure.quasiMeasurePreserving_snd.ae
      (d.finite_sum Finset.univ c (B ∘ g))] with z hz ha hb
    rw [Function.comp_apply,hc]
    simp only [x,map_sum,map_smul,hz,mul_add,Finset.sum_add_distrib]
    simp only [Function.comp_apply] at ha hb
    rw [ha,hb]
  · apply Measure.map_congr
    filter_upwards [d.finite_sum Finset.univ c g] with z hz
    rw [Function.comp_apply,hc]
    exact hz

/-- A splitting isometry, including both spatial replacement and
orthogonal Gaussian rotation, preserves all cylindrical laws. -/
theorem mixed :
    (P.prod P).map Q = P.map (fun z u => d.read u z) := by
  have hy : Measurable (fun z u => d.read u z) :=
    measurable_pi_lambda _ fun u => d.measurable u
  apply ext_of_generate_finite (measurableCylinders (fun _ : H => ℝ))
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders
  · intro S hS
    obtain ⟨j,C,hC,rfl⟩ := (mem_measurableCylinders _).mp hS
    have hr : Measurable (j.restrict : (H → ℝ) → (j → ℝ)) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply (i : H)
    rw [cylinder,← Measure.map_apply hr hC,← Measure.map_apply hr hC,
      Measure.map_map hr hm,Measure.map_map hr hy]
    exact congrArg (fun M : Measure (j → ℝ) => M C)
      (d.finite_mixed A B ho Q hm hQ (fun i : j => i.val))
  · rw [Measure.map_apply hm MeasurableSet.univ,Measure.map_apply hy MeasurableSet.univ,
      preimage_univ,preimage_univ,measure_univ,measure_univ]

end Critical.Tangent.Cylindrical.Gauss
