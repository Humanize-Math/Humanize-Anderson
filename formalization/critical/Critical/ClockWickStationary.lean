import Critical.ClockWickSum

/-! Conservation of momentum and the off-diagonal part of the mean derivative. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 350000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}




def c₂ (μ : Measure Z) (V : Z → UnitTorusOperator) (p q : Frequencies) :=
  uvOrderedCumulant μ ![sample V p,sample V q]

def c₃ (μ : Measure Z) (V : Z → UnitTorusOperator) (p q u : Frequencies) :=
  uvOrderedCumulant μ ![sample V p,sample V q,sample V u]

def c₄ (μ : Measure Z) (V : Z → UnitTorusOperator) (p q u w : Frequencies) :=
  uvOrderedCumulant μ ![sample V p,sample V q,sample V u,sample V w]

variable (h : Inputs V D a x) (hs : Stationary μ V x)
include h

theorem second_center (μ : Measure Z) [IsProbabilityMeasure μ] (p q : Frequencies) :
    c₂ μ V p q = ∫ z, centered μ V p z * centered μ V q z ∂μ := by
  let k := ![p,q]
  have hi : (fun i => sample V (k i)) = ![sample V p,sample V q] := by
    funext i
    fin_cases i <;> rfl
  have he := (tested_cumulant h μ k).trans
    (center h μ k (by decide) (fun i => average μ V (k i))).symm
  rw [hi] at he
  conv_rhs at he => rw [uvOrderedCumulant_two]
  change c₂ μ V p q = _
  refine he.trans ?_
  change (∫ z, centered μ V p z * centered μ V q z ∂μ) -
    (∫ z, centered μ V p z ∂μ)*(∫ z, centered μ V q z ∂μ) = _
  rw [centered_zero h,zero_mul,sub_zero]

theorem third_center (μ : Measure Z) [IsProbabilityMeasure μ] (p q u : Frequencies) :
    c₃ μ V p q u = ∫ z, centered μ V p z * centered μ V q z * centered μ V u z ∂μ := by
  let k := ![p,q,u]
  have hi : (fun i => sample V (k i)) = ![sample V p,sample V q,sample V u] := by
    funext i
    fin_cases i <;> rfl
  have hi' : (fun i z => sample V (k i) z - average μ V (k i)) =
      ![centered μ V p,centered μ V q,centered μ V u] := by
    funext i
    fin_cases i <;> rfl
  have he := (tested_cumulant h μ k).trans
    (center h μ k (by decide) (fun i => average μ V (k i))).symm
  rw [hi,hi'] at he
  obtain ⟨_,hp⟩ := bounded h μ p
  obtain ⟨_,hq⟩ := bounded h μ q
  obtain ⟨_,hu⟩ := bounded h μ u
  have hh := Force.split_two μ hp hq hu
  rw [centered_zero h,centered_zero h,zero_mul,mul_zero,add_zero,add_zero] at hh
  rw [c₃,he,← hh,Force.covariance,centered_zero h,mul_zero,sub_zero]
  rfl

include hs

theorem second_vanish (p q : Frequencies)
    (hp : p.2-p.1+(q.2-q.1) ≠ 0) : c₂ μ V p q = 0 := by
  obtain ⟨u,hu⟩ := exists_unitTorus_character_ne_one hp
  let k := ![p,q]
  let Y (z : Ends (Fin 2)) := test x k z * tensor μ V x z
  have h₀ : c₂ μ V p q = ∫ z, Y z := by
    have hh := tested_cumulant h μ k
    rw [show (fun i => sample V (k i)) = ![sample V p,sample V q] by
      funext i; fin_cases i <;> rfl] at hh
    exact hh
  have he (z : Ends (Fin 2)) :
      Y (z + fun _ => -u) = compactTorusCharacter 1 (p.2-p.1+(q.2-q.1)) u * Y z := by
    unfold Y
    rw [show tensor μ V x (z + fun _ => -u) = tensor μ V x z from hs 2 (-u) z]
    simp only [test,Fin.prod_univ_two,Pi.add_apply,← sub_eq_add_neg]
    rw [read_translate x (k 0) (z (0,false),z (0,true)) u,
      read_translate x (k 1) (z (1,false),z (1,true)) u,compactTorusCharacter_add_modes]
    change compactTorusCharacter 1 (p.2-p.1) u * read x p _ *
      (compactTorusCharacter 1 (q.2-q.1) u * read x q _) * tensor μ V x z = _
    dsimp only [k,Matrix.cons_val_zero,Matrix.cons_val_one]
    ring
  letI : BorelSpace (Ends (Fin 2)) := ends_borel
  have hd : MeasurePreserving (fun z : Ends (Fin 2) => fun j => z j + -u)
      (volume : Measure (Ends (Fin 2))) volume := by
    rw [volume_pi]
    exact measurePreserving_pi (fun _ : Fin 2 × Bool => (volume : Measure UnitTorus))
      (fun _ => volume) (fun _ => measurePreserving_add_right volume (-u))
  have hi : compactTorusCharacter 1 (p.2-p.1+(q.2-q.1)) u * (∫ z, Y z) = ∫ z, Y z := by
    rw [← integral_const_mul]
    refine Eq.trans ?_ (MeasurePreserving.integral_comp'
      (f := MeasurableEquiv.addRight (show Ends (Fin 2) from fun _ => -u)) hd Y)
    exact integral_congr_ae (.of_forall fun z => (he z).symm)
  exact h₀.trans ((mul_eq_zero.mp (show
    (compactTorusCharacter 1 (p.2-p.1+(q.2-q.1)) u-1)*(∫ z, Y z) = 0 by
      rw [sub_mul,hi,one_mul,sub_self])).resolve_left (sub_ne_zero.mpr hu))

theorem velocity_off (m k : Grid 4) (hm : k ≠ m) : average μ D (k,m) = 0 := by
  have hi := velocity_average h μ (k,m)
    (show CBound (fun _ : Z => (1:ℂ)) 1 from ⟨measurable_const, zero_le_one,fun _ => norm_one.le⟩)
  simp only [mul_one] at hi
  refine hi.unique ?_
  refine (show HasSum (fun _ : Grid 4 => (0:ℂ)) 0 from hasSum_zero).congr_fun fun l => ?_
  have hz : l-k+(m-l) ≠ 0 := by rw [show l-k+(m-l) = m-k by abel]; exact sub_ne_zero.mpr hm.symm
  have he := second_vanish h hs (k,l) (l,m) hz
  rw [c₂,uvOrderedCumulant_two,sub_eq_zero] at he
  change (∫ z, link V (k,m) l z ∂μ) = average μ V (k,l)*average μ V (l,m) at he
  rw [he]
  by_cases hk : k = l
  · rw [off h hs m l (hk ▸ hm),mul_zero,mul_zero]
  · rw [off h hs l k hk,zero_mul,mul_zero]

end Critical.TwoLoop.Physical.Character
