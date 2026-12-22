import Critical.ModulationModes

/-! A translated Fourier multiplier and its commutator with a
character. The second commutator retains the central difference. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Modulation
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance modTranslateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance modTranslateTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → Op}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)


def Translated (T : Op) (l : I) (b : I → ℝ) :=
  ∀ (u : H) (j : I), (torusOperatorFourierBasis 1).repr (T u) (l+j) = (b j : ℂ)*(torusOperatorFourierBasis 1).repr u j

variable {l : I} {b : I → ℝ}

theorem shift_norm : ‖shift k‖ ≤ 1 := by
  refine (torusMultiplication_norm_le (phase k)).trans ?_
  apply (ContinuousMap.norm_le _ zero_le_one).mpr
  intro x
  simp [phase,torusFourierMonomial,norm_prod,Circle.norm_coe]

theorem Translated.norm (h : Translated M l b) (ha : 0 ≤ A) (hb : ∀ j, |b j| ≤ A) :
    ‖M‖ ≤ A := by
  let c (j : I) := (b j : ℂ)
  have hc (j) : ‖c j‖ ≤ A := by
    rw [show c j = (b j : ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs]
    exact hb j
  let T := torusFourierMultiplier (L := 1) c ha hc
  have he : M = shift l*T := by
    ext u : 1
    apply (torusOperatorFourierBasis 1).repr.injective
    ext j
    obtain ⟨i,rfl⟩ : ∃ i, j=l+i := ⟨j-l,by abel⟩
    rw [h u i,ContinuousLinearMap.mul_apply,shift_repr]
    unfold T
    rw [torusFourierMultiplier_repr]
  rw [he]
  refine (norm_mul_le _ _).trans ((mul_le_mul (shift_norm _) ?_ (norm_nonneg _) zero_le_one).trans_eq
    (one_mul _))
  exact torusFourierMultiplier_norm_le _ _ _

theorem Translated.next (h : Translated M l b) :
    Translated (bracket (shift k) M) (k+l) (fun j => b (k+j)-b j) := by
  intro u j
  rw [bracket,ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,map_sub,lp.coeFn_sub,Pi.sub_apply,
    show k+l+j=l+(k+j) by abel,h _ _,shift_repr,show l+(k+j)=k+(l+j) by abel,shift_repr,h _ _,
    Complex.ofReal_sub,sub_mul]

theorem Translated.twice (h : Translated M l b) :
    Translated (double (shift k) M) (k+(k+l))
      (fun j => b (k+(k+j))-b (k+j)-(b (k+j)-b j)) :=
  (h.next k).next k

end Critical.Trajectory.FirstContact.Outer.Modulation
