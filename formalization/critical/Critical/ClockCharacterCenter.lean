import Critical.ClockCharacter

/-! Translation invariance centers every Fourier coefficient by the scalar diagonal mean. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 190000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}


def average (μ : Measure Z) (V : Z → UnitTorusOperator) (k : Frequencies) :=
  ∫ z, sample V k z ∂μ

def centered (μ : Measure Z) (V : Z → UnitTorusOperator) (k : Frequencies) (z : Z) :=
  sample V k z - average μ V k

theorem read_translate (x : ℝ) (k : Frequencies) (p : Pair) (u : UnitTorus) :
    read x k (p.1-u,p.2-u) = compactTorusCharacter 1 (k.2-k.1) u * read x k p := by
  have he : conj (compactTorusCharacter 1 k.1 u) = compactTorusCharacter 1 (-k.1) u :=
    (congrArg (fun f : C(UnitTorus, ℂ) ↦ f u)
      (taggedStochasticCharacter4_neg_eq_star (L := 1) k.1)).symm
  rw [show k.2-k.1 = -k.1+k.2 by abel]
  simp only [read,torusOperatorModeFn_sub,map_mul,he,compactTorusCharacter_add_modes]
  ring

theorem vanish (Y : Ends (Fin 1) → ℂ) (u : UnitTorus) {c : ℂ} (hu : c ≠ 1)
    (he : ∀ z, Y (z + fun _ => -u) = c * Y z) : (∫ z, Y z) = 0 := by
  letI : BorelSpace (Ends (Fin 1)) := ends_borel
  have hs : MeasurePreserving (fun z : Ends (Fin 1) => fun j => z j + -u)
      (volume : Measure (Ends (Fin 1))) volume := by
    rw [volume_pi]
    exact measurePreserving_pi (fun _ : Fin 1 × Bool => (volume : Measure UnitTorus))
      (fun _ => volume) (fun _ => measurePreserving_add_right volume (-u))
  have hi : c*(∫ z, Y z) = ∫ z, Y z := by
    rw [← integral_const_mul]
    refine Eq.trans ?_ (MeasurePreserving.integral_comp'
      (f := MeasurableEquiv.addRight (show Ends (Fin 1) from fun _ => -u)) hs Y)
    exact integral_congr_ae (.of_forall fun z => (he z).symm)
  exact (mul_eq_zero.mp (show (c-1)*(∫ z, Y z) = 0 by
    rw [sub_mul,hi,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr hu)

variable (h : Inputs V D a x)
include h

theorem off (hs : Stationary μ V x) (m k : Grid 4) (hm : k ≠ m) :
    average μ V (k,m) = 0 := by
  obtain ⟨u,hu⟩ := exists_unitTorus_character_ne_one (sub_ne_zero.mpr hm.symm)
  let Y (z : Ends (Fin 1)) := test x (fun _ => (k,m)) z * tensor μ V x z
  have h₀ : average μ V (k,m) = ∫ z, Y z := by
    have hh := tested_cumulant h μ (fun _ : Fin 1 => (k,m))
    rw [uvOrderedCumulant_fin_one] at hh
    exact hh
  have he (z : Ends (Fin 1)) :
      Y (z + fun _ => -u) = compactTorusCharacter 1 (m-k) u * Y z := by
    unfold Y
    rw [show tensor μ V x (z + fun _ => -u) = tensor μ V x z from hs 1 (-u) z]
    simp only [test,Fin.prod_univ_one,Pi.add_apply,← sub_eq_add_neg]
    rw [read_translate x (k,m) (z (0,false),z (0,true)) u,mul_assoc]
  exact h₀.trans (vanish Y u hu he)

theorem bounded (μ : Measure Z) (k : Frequencies) :
    ∃ B, CBound (centered μ V k) B := by
  obtain ⟨A,hA⟩ := h.test (torusOperatorMode 1 k.2) (torusOperatorMode 1 k.1)
  have he : sample V k = fun z =>
      conj ⟪V z (torusOperatorMode 1 k.2),torusOperatorMode 1 k.1⟫_ℂ :=
    funext fun _ => by simp only [sample,torusOperatorKernelCoeff,torusOperatorFourierBasis_apply,inner_conj_symm]
  have hh : CBound (sample V k) A := he.symm ▸ hA.conjugate
  exact ⟨A+‖average μ V k‖, hh.meas.sub measurable_const,
    add_nonneg hh.nonneg (norm_nonneg _),fun z =>
      (norm_sub_le _ _).trans (add_le_add (hh.size z) le_rfl)⟩

theorem centered_zero (μ : Measure Z) [IsProbabilityMeasure μ] (k : Frequencies) :
    (∫ z, centered μ V k z ∂μ) = 0 := by
  obtain ⟨A,hA⟩ := h.test (torusOperatorMode 1 k.2) (torusOperatorMode 1 k.1)
  have he : sample V k = fun z =>
      conj ⟪V z (torusOperatorMode 1 k.2),torusOperatorMode 1 k.1⟫_ℂ :=
    funext fun _ => by simp only [sample,torusOperatorKernelCoeff,torusOperatorFourierBasis_apply,inner_conj_symm]
  have hh : CBound (sample V k) A := he.symm ▸ hA.conjugate
  simp only [centered,integral_sub hh.integrable (integrable_const _),
    integral_const,measureReal_univ_eq_one,one_smul,average,sub_self]

theorem reverse (μ : Measure Z) (k : Frequencies) (z : Z) :
    centered μ V k.swap z = conj (centered μ V k z) := by
  have he (z) : sample V k.swap z = conj (sample V k z) := by
    simp only [sample,torusOperatorKernelCoeff,torusOperatorFourierBasis_apply,inner_conj_symm,h.symm,
      Prod.fst_swap,Prod.snd_swap]
  simp only [centered,average,he,map_sub,integral_conj]

end Critical.TwoLoop.Physical.Character
