import Critical.ModulationModes

/-! The second difference is applied to the exact remainder for
the same physical realization. The identity includes all insertions. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Modulation
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance modScreenFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance modScreenTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → Op}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

def difference (k : I) (T : Ω → Op) (z : Ω) :=
  probeValue T (-k) z - 2*probeValue T 0 z + probeValue T k z

theorem drift (M : Op) (hr : 0 ≤ r) (hd : |c-1| ≤ d) :
    SmoothAt M (massDrift c) r d := by
  have he : bracket M (massDrift c) = 0 := by
    rw [massDrift,bracket,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,sub_self]
  have h := (abs_nonneg _).trans hd
  refine ⟨?_,by rw [he,norm_zero]; positivity,?_⟩
  · have hs : ‖massDrift c‖ ≤ ‖((c-1:ℝ):ℂ)‖ :=
      physicalTorusScalarOperator_norm_le _
    rw [Complex.norm_real,Real.norm_eq_abs] at hs
    exact hs.trans hd
  · rw [double,he,bracket,zero_mul,mul_zero,sub_zero,norm_zero]
    positivity

def Checks (r v a b g c : ℝ) :=
  TrialBounds P (shift (-k)) (torusOperatorMode 1 k)
    (y.a.shortGreen y.s) (massDrift c) (freeNoise φ W i g) y.bare r v a b

theorem contact_price (h : Checks k φ W i y r v a b γ c)
    (h' : Checks (-k) φ W i y r v a b γ c)
    (hr : 0 ≤ r) (hd : |c-1| ≤ d)
    (hR : ∀ z, SmoothAt (shift k) (y.G z) r C) (hc : 0 ≤ C) :
    Majorized P (difference k (remainder φ W i y γ c)) (fullPrice r v a b d C) := by
  unfold Checks at h h'
  rw [neg_neg] at h'
  have hu (z) (u v : H) : ⟪u,y.bare z v⟫_ℂ = ⟪y.bare z u,v⟫_ℂ := by
    rw [Contact.bare,ContinuousLinearMap.neg_apply,ContinuousLinearMap.neg_apply,
      inner_neg_right,inner_neg_left,y.b.symm]
  have hn (z) (u v : H) :
      ⟪u,freeNoise φ W i γ z v⟫_ℂ = ⟪freeNoise φ W i γ z u,v⟫_ℂ := by
    rw [freeNoise,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
      inner_smul_left,inner_smul_right,Complex.conj_ofReal,torusMultiplication_symmetric _
        (fun x => Complex.conj_eq_iff_im.mpr (φ.sample_real W i.ε z x))]
  have hh := trial_estimate h h' (shift_dual k)
    ((torusOperatorMode_orthonormal 1).norm_eq_one _).le
    ((torusOperatorMode_orthonormal 1).norm_eq_one _).le hr (drift _ hr hd) (drift _ hr hd)
    hR hc (fun z => (frozen_steps y z).1) (fun z => (frozen_steps y z).2)
    (fun _ _ => (y.a.sym_short _ _ _).symm) hn hu
  have he (z) : y.bare z + y.bare z*y.G z*y.bare z -
      Born.polynomial (y.a.shortGreen y.s) (freeNoise φ W i γ z) (massDrift c) =
      remainder φ W i y γ c z := by
    rw [show y.bare z+y.bare z*y.G z*y.bare z = y.field z by
      rw [Contact.bare,neg_mul,neg_mul,mul_neg,neg_neg,Contact.field],y.return_error]
    rfl
  simp_rw [he,shift_price] at hh
  exact hh

end Critical.Trajectory.FirstContact.Outer.Modulation
