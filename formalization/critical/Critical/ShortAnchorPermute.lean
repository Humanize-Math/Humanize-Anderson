import Critical.ShortAnchorOrdered

/-! Identification of the product of endpoint-pair laws with Haar
measure on the indexed endpoints of an ordered cumulant. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Alarm Filter HeatVectors
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a w : ℝ} {b : Record.Band φ W N D ξ a}
  (y : ShortAt b w) (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)

local notation "d₀" => y.random hw h₁ z
local notation "e₀" => y.heated hw h₁ z
local notation "μ₀" => (normalProduct P : Measure (Ω × ℝ))
local notation "ν₀" => (volume : Measure UnitTorus)
local notation "r₀" => y.rawDensity hw h₁ z (μ₀)
local notation "f₀" => preProfile hw h₁ z


namespace Ordered
open Alarm.Mass

abbrev Nodes (n : ℕ) := Force.Ends (Fin n)

def atEnd {n : ℕ} (p : Nodes n) (i : Fin n) : Ends := (p (i,false),p (i,true))

private def pick (p : Ends) (b : Bool) : UnitTorus := if b then p.2 else p.1

def perm₃ : Nodes 3 ≃ᵐ Triple Ends where
  toFun p := ((atEnd p 0,atEnd p 1),atEnd p 2)
  invFun v i := pick (![v.1.1,v.1.2,v.2] i.1) i.2
  left_inv p := by
    funext ⟨i,b⟩
    fin_cases i <;> cases b <;> rfl
  right_inv _ := rfl
  measurable_toFun := by simp only [Equiv.coe_fn_mk,atEnd]; fun_prop
  measurable_invFun := by
    apply measurable_pi_lambda
    rintro ⟨i,b⟩
    fin_cases i <;> cases b <;> simp [pick] <;> fun_prop

def perm₄ : Nodes 4 ≃ᵐ Four where
  toFun p := ((atEnd p 0,atEnd p 1),atEnd p 2,atEnd p 3)
  invFun v i := pick (![v.1.1,v.1.2,v.2.1,v.2.2] i.1) i.2
  left_inv p := by
    funext ⟨i,b⟩
    fin_cases i <;> cases b <;> rfl
  right_inv _ := rfl
  measurable_toFun := by simp only [Equiv.coe_fn_mk,atEnd]; fun_prop
  measurable_invFun := by
    apply measurable_pi_lambda
    rintro ⟨i,b⟩
    fin_cases i <;> cases b <;> simp [pick] <;> fun_prop

private def box {n : ℕ} (s : Fin n × Bool → Set UnitTorus) (i : Fin n) :=
  s (i,false) ×ˢ s (i,true)

theorem triple : MeasurePreserving perm₃ volume tripleLaw := by
  apply MeasurePreserving.symm (e := perm₃.symm)
  refine ⟨perm₃.symm.measurable,?_⟩
  rw [volume_pi]
  symm
  apply Measure.pi_eq
  intro s hs
  have he : perm₃.symm ⁻¹' Set.pi Set.univ s = (box s 0 ×ˢ box s 1) ×ˢ box s 2 := by
    ext p
    rw [Set.mem_preimage,Set.mem_pi]
    constructor
    · exact fun h => ⟨⟨⟨h (0,false) trivial,h (0,true) trivial⟩,
        ⟨h (1,false) trivial,h (1,true) trivial⟩⟩,⟨h (2,false) trivial,h (2,true) trivial⟩⟩
    · rintro h ⟨i,b⟩ _
      fin_cases i <;> cases b
      · exact h.1.1.1
      · exact h.1.1.2
      · exact h.1.2.1
      · exact h.1.2.2
      · exact h.2.1
      · exact h.2.2
  rw [Measure.map_apply perm₃.symm.measurable (MeasurableSet.univ_pi hs),he]
  simp only [tripleLaw,box,endpointLaw,Measure.prod_prod,Fintype.prod_prod_type,
    Fintype.prod_bool,Fin.prod_univ_three]
  ring

theorem fourth : MeasurePreserving perm₄ volume fourthLaw := by
  apply MeasurePreserving.symm (e := perm₄.symm)
  refine ⟨perm₄.symm.measurable,?_⟩
  rw [volume_pi]
  symm
  apply Measure.pi_eq
  intro s hs
  have he : perm₄.symm ⁻¹' Set.pi Set.univ s =
      (box s 0 ×ˢ box s 1) ×ˢ (box s 2 ×ˢ box s 3) := by
    ext p
    rw [Set.mem_preimage,Set.mem_pi]
    constructor
    · exact fun h => ⟨⟨⟨h (0,false) trivial,h (0,true) trivial⟩,
        ⟨h (1,false) trivial,h (1,true) trivial⟩⟩,⟨⟨h (2,false) trivial,h (2,true) trivial⟩,
        ⟨h (3,false) trivial,h (3,true) trivial⟩⟩⟩
    · rintro h ⟨i,b⟩ _
      fin_cases i <;> cases b
      · exact h.1.1.1
      · exact h.1.1.2
      · exact h.1.2.1
      · exact h.1.2.2
      · exact h.2.1.1
      · exact h.2.1.2
      · exact h.2.2.1
      · exact h.2.2.2
  rw [Measure.map_apply perm₄.symm.measurable (MeasurableSet.univ_pi hs),he]
  simp only [fourthLaw,box,endpointLaw,Measure.prod_prod,Fintype.prod_prod_type,
    Fintype.prod_bool,Fin.prod_univ_four]
  ring

end Ordered
end Critical.ShortTest.ShortAt
