import Critical.ModulationLip
import Critical.AlarmMassSupport

/-! On a cell the character may be centered separately in
each commutator. Both the input and the output are localized. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Modulation
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance modLocalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance modLocalTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → Op}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

open Shield.Alarm Shield.Alarm.Mass Seed Set
variable {w : ℝ} {x : UnitTorus} {b : Seed.Cover w}

def deviation (x : UnitTorus) : Op := shift k - phase k x • (1:Op)

theorem deviation_ae (x : UnitTorus) (u : H) :
    ∀ᵐ z ∂(volume : Measure UnitTorus), deviation k x u z = (phase k z - phase k x)*u z := by
  filter_upwards [Lp.coeFn_sub (shift k u) (phase k x • u),Lp.coeFn_smul (phase k x) u,
    torusMultiplication_coe (phase k) u] with z h₁ h₂ h₃
  rw [deviation,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply,h₁,Pi.sub_apply,h₂,Pi.smul_apply,smul_eq_mul,shift,h₃,sub_mul]

theorem deviation_inside (hf : Inside f x w) : Inside (deviation k x f) x w := by
  filter_upwards [hf,deviation_ae k x f] with z hz he hh
  rw [he,hz hh,mul_zero]

theorem deviation_norm (hk : squareSum (periodicFrequency 1 k) ≤ 128) (hw : 0 ≤ w)
    (hf : Inside f x w) : ‖deviation k x f‖ ≤ 128*w*‖f‖ := by
  have hh : 0 ≤ 128*w := by positivity
  let c := ((128*w:ℝ):ℂ)
  have he : ‖c‖ = 128*w := by unfold c;rw [Complex.norm_real,Real.norm_of_nonneg hh]
  rw [← he,← norm_smul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hf,deviation_ae k x f,Lp.coeFn_smul c f] with z hz h₁ h₂
  rw [h₁,h₂,Pi.smul_apply,norm_smul,norm_mul,he]
  by_cases hu : z ∈ Shield.testing w x
  · exact mul_le_mul_of_nonneg_right ((spatial k hk z x).trans
      (mul_le_mul_of_nonneg_left (show dist z x ≤ w from hu) (by norm_num))) (norm_nonneg _)
  · rw [hz hu,norm_zero,mul_zero,mul_zero]

def Localized (b : Seed.Cover w) (T : Op) (A : ℝ) :=
  ∀ j (f : H), Inside f (b.center j) w →
    Inside (T f) (b.center j) (2*w) ∧ ‖T f‖ ≤ A*‖f‖

theorem Localized.next (h : Localized b M A) (ha : 0 ≤ A) (hw : 0 ≤ w)
    (hk : squareSum (periodicFrequency 1 k) ≤ 128) :
    Localized b (bracket (shift k) M) (384*w*A) := by
  intro j u hu
  let x := b.center j
  have he : bracket (shift k) M u = M (deviation k x u) - deviation k x (M u) := by
    simp only [bracket,ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
      deviation,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,map_sub,map_smul]
    abel
  rw [he]
  obtain ⟨hl,hm⟩ := h j _ (deviation_inside k hu)
  obtain ⟨hr,hn⟩ := h j u hu
  constructor
  · simpa only [neg_one_smul,sub_eq_add_neg] using
      hl.add ((deviation_inside k hr).smul (-1))
  refine (norm_sub_le _ _).trans ((add_le_add (hm.trans (mul_le_mul_of_nonneg_left
    (deviation_norm k hk hw hu) ha)) ((deviation_norm k hk (by positivity) hr).trans
      (mul_le_mul_of_nonneg_left hn (by positivity)))).trans_eq ?_)
  ring

end Critical.Trajectory.FirstContact.Outer.Modulation
