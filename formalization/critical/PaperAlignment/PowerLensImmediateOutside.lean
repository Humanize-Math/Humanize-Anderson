import PaperAlignment.PowerLensContactPrice

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory Filter Set Critical.Tangent.Even
open scoped ENNReal
set_option Elab.async false
set_option maxHeartbeats 1300000

variable {α G : Type} [MeasurableSpace α] [NormedAddCommGroup G]
  {μ : Measure α} {A H : ℝ} {S : Set α} {V : α → G}


variable [IsProbabilityMeasure μ]

theorem immediate_failure {F E G D D' : Set α} {Y T U c : ℝ} (ha : 1 ≤ A)
    (hy : 256*(c+66) ≤ Y) (ht : 256*(c+66) ≤ T) (hu : 256*(c+66) ≤ U)
    (hf : μ.real Fᶜ ≤ Real.exp (-Y*A))
    (hg : μ.real Gᶜ ≤ Real.exp (-Y*A))
    (he : μ.real E ≤ Real.exp (-T*A))
    (hd : μ.real D ≤ 2*Real.exp (-(256*(c+66))*A))
    (hd' : μ.real D' ≤ 3*Real.exp (-U*A)) :
    μ.real ((F ∩ Eᶜ) ∩ (G ∩ Dᶜ ∩ D'ᶜ))ᶜ ≤ Real.exp (-(256*(c+65))*A) := by
  have hp : 0 ≤ A := by linarith
  let R := Real.exp (-(256*(c+66))*A)
  have hc {t : ℝ} (h : 256*(c+66) ≤ t) : Real.exp (-t*A) ≤ R :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) hp)
  have hh : μ.real ((F ∩ Eᶜ) ∩ (G ∩ Dᶜ ∩ D'ᶜ))ᶜ ≤ 8*R := by
    simp only [compl_inter,compl_compl]
    refine (measureReal_union_le _ _).trans ?_
    have h₁ := (measureReal_union_le Fᶜ E).trans (add_le_add (hf.trans (hc hy)) (he.trans (hc ht)))
    have h₂ := (measureReal_union_le Gᶜ D).trans (add_le_add (hg.trans (hc hy)) hd)
    have h₃ := (measureReal_union_le (Gᶜ ∪ D) D').trans
      (add_le_add h₂ (hd'.trans (mul_le_mul_of_nonneg_left (hc hu) (by norm_num))))
    refine (add_le_add h₁ h₃).trans ?_
    unfold R
    exact le_of_eq (by ring)
  refine hh.trans ((mul_le_mul_of_nonneg_right
    (show (8:ℝ) ≤ Real.exp (256*A) by linarith only [ha,Real.add_one_le_exp (256*A)])
    (Real.exp_pos _).le).trans_eq ?_)
  rw [←Real.exp_add]
  ring_nf

theorem immediate_remove {U F Z : Set α} {c K Q : ℝ} {v : ℕ}
    (_hA : 0 < A) (hv : Real.exp (-2*A) ≤ (A^v)⁻¹)
    (_hh : 0 ≤ H) (hQ : 0 ≤ Q) (hhQ : H ≤ Real.exp A*Q)
    (hF : MeasurableSet F) (hZ : MeasurableSet Z) (hU : MeasurableSet U)
    (hB : Bound μ 256 V (Real.exp ((c+62)*A)*H))
    (h : μ.real (F ∩ Z)ᶜ ≤ Real.exp (-(256*(c+65))*A))
    (hg : Bound ((μ.restrict (F ∩ U)).restrict Z) 128 V (K*((A^v)⁻¹*Q))) :
    Bound μ 128 (U.indicator V) ((K+1)*((A^v)⁻¹*Q)) := by
  have hl : Bound (μ.restrict (F ∩ Z)ᶜ) 128 V ((A^v)⁻¹*Q) := by
    refine (hB.shorten (by decide : 128 ≤ 256) (by decide) _).mono ?_
    refine (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow measureReal_nonneg h (by norm_num)) hB.pos).trans ?_
    rw [←Real.exp_mul]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhQ
      (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hv hQ)
    rw [←mul_assoc,mul_right_comm _ Q,←Real.exp_add,←Real.exp_add]
    exact le_of_eq (by push_cast; ring_nf)
  have ht := hg.indicator hZ
  have hs := ht.indicator (hF.inter hU)
  rw [add_mul,one_mul]
  refine (hs.add (hl.indicator (hF.inter hZ).compl) (by decide)).major
    (hB.measured.indicator hU) ?_
  refine .of_forall fun z => ?_
  by_cases hu : z ∈ U
  · by_cases hfz : z ∈ F ∩ Z
    · simp [hu,hfz.1,hfz.2]
    · have hnot : z ∉ F ∩ U ∩ Z := fun he => hfz ⟨he.1.1,he.2⟩
      rw [Set.indicator_indicator,Set.indicator_of_not_mem hnot,
        Set.indicator_of_mem (show z ∈ (F ∩ Z)ᶜ from hfz),Set.indicator_of_mem hu]
      simp
  rw [Set.indicator_of_not_mem hu,norm_zero]
  exact norm_nonneg _

end Critical.Shield.Method.Vary.Gauge.Board
end
