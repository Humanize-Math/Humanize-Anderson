import Critical.StayStationary
import Critical.StayPath
import Critical.ShiftLayers

/-! A prefix only needs the translation law of the clipped start and
its full masks. Transport the screened Green operator before forming
the scaled, centered random potential. -/
noncomputable section
namespace Critical.Trajectory.FirstContact
open PAM4D FixedMass MeasureTheory Modes Stay ShortTest RealAxis
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000

variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Ω)}
  {N L δ K : ℝ} {p : Record.Point N L} {y : Contact Ω δ} {f : UnitTorusL2}
  (h : Stopped p φ W y f K)

structure Stopped.Shifts : Prop where
  heat : ∀ i < h.m, ∀ z x u : UnitTorus,
    (h.layer i).χ (x-z,u-z) = (h.layer i).χ (x,u)
  masks : ∀ z : UnitTorus, ∃ π : Measure (Ω × Ω),
    π.map Prod.fst = (Q : Measure Ω) ∧ π.map Prod.snd = (Q : Measure Ω) ∧
    ∀ᵐ x ∂π, (∀ u : UnitTorusDomain,
      (h.layer 0).start.A x.2 (p.translateDomain z u) =
        torusTranslationIsometry z ((h.layer 0).start.A x.1 u)) ∧
      ∀ i < h.m, (h.layer i).K (fun _ => true) x.2 =
        torusTranslateOperator z ((h.layer i).K (fun _ => true) x.1)

private theorem next (i : ℕ) (hi : i < h.m) (x : Ω) (u : UnitTorusDomain) :
    (h.layer (i+1)).start.A x u = (h.layer i).start.A x u +
      (h.layer i).U (fun _ => true) x (u:UnitTorusL2) := by
  rw [← h.join i hi x,Modes.Sample.apply,Modes.Sample.apply]
  exact (add_assoc _ _ _).symm

variable {h}

theorem Stopped.Shifts.stages (a : h.Shifts) {z : UnitTorus} {x w : Ω}
    (h₀ : ∀ u : UnitTorusDomain, (h.layer 0).start.A w (p.translateDomain z u) =
      torusTranslationIsometry z ((h.layer 0).start.A x u))
    (hk : ∀ i < h.m, (h.layer i).K (fun _ => true) w =
      torusTranslateOperator z ((h.layer i).K (fun _ => true) x)) :
    ∀ u : UnitTorusDomain, y.b.A w (p.translateDomain z u) =
      torusTranslationIsometry z (y.b.A x u) := by
  have ht (i : ℕ) (hi : i ≤ h.m) (u : UnitTorusDomain) :
      (h.layer i).start.A w (p.translateDomain z u) =
        torusTranslationIsometry z ((h.layer i).start.A x u) := by
    induction i with
    | zero => exact h₀ u
    | succ i ih =>
      rw [next h i hi,next h i hi,ih (Nat.le_of_succ_le hi),
        p.translateDomain_coe,ShiftLayers.correction_apply _ z (a.heat i hi z) (hk i hi),map_add]
  rw [← h.last]
  exact ht _ le_rfl

theorem Contact.shift (z : UnitTorus) {x w : Ω}
    (hb : ∀ u : UnitTorusDomain, y.b.A w (p.translateDomain z u) =
      torusTranslationIsometry z (y.b.A x u)) (f : UnitTorusL2) :
    y.d.V w (torusTranslationIsometry z f) = torusTranslationIsometry z (y.d.V x f) := by
  have hl (v : UnitTorusL2) :
      y.a.L y.s (torusTranslationIsometry z v) = torusTranslationIsometry z (y.a.L y.s v) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [repr_shift,HeatSymbol.L,torusFourierMultiplier_repr,torusFourierMultiplier_repr,
      repr_shift,mul_assoc]
  have hg (v : UnitTorusL2) :
      y.G w (torusTranslationIsometry z v) = torusTranslationIsometry z (y.G x v) := by
    let u : UnitTorusDomain := ⟨y.G x v,(y.inverse x).inDomain v⟩
    have hu : y.T x u = v := (y.inverse x).apply_inverse v
    have he : y.T w (p.translateDomain z u) = torusTranslationIsometry z v := by
      conv_rhs => rw [← hu]
      rw [T,T,HeatSymbol.screened_apply,HeatSymbol.screened_apply,hb,p.translateDomain_coe,
        hl,map_add]
    rw [← he,(y.inverse w).inverse_apply,p.translateDomain_coe]
  have hf (v : UnitTorusL2) :
      y.a.F y.s (torusTranslationIsometry z v) = torusTranslationIsometry z (y.a.F y.s v) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [repr_shift,HeatSymbol.F,torusFourierMultiplier_repr,torusFourierMultiplier_repr,
      repr_shift,mul_assoc]
  have hk (v : UnitTorusL2) : y.a.shortGreen y.s (torusTranslationIsometry z v) =
      torusTranslationIsometry z (y.a.shortGreen y.s v) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [repr_shift,HeatSymbol.shortGreen,torusFourierMultiplier_repr,
      torusFourierMultiplier_repr,repr_shift,mul_assoc]
  simp only [Contact.d,HeatSymbol.effective,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,hf,hg,hk,map_neg]
  rw [← map_sub,hf]

theorem Stopped.Shifts.covariant (a : h.Shifts) : Covariant Q y.d := by
  intro z
  obtain ⟨π,hl,hr,ht⟩ := a.masks z
  exact ⟨π,hl,hr,ht.mono fun _ hx => Contact.shift z (a.stages hx.1 hx.2)⟩

end Critical.Trajectory.FirstContact
