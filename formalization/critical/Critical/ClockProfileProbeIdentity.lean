import Critical.ClockProfileProbe

/-! The weighted first cumulant estimates the actual Fourier probes. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)




variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}



open Shield.Alarm.Mass.Force
namespace Projection
variable {x : ℝ} (k : Grid 4)
local notation "w" => Real.exp x
local notation "Edge" => UnitTorus × UnitTorus


local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {V D' : Z → UnitTorusOperator} {H : RealAxis.HeatSymbol} [IsProbabilityMeasure μ]
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))

private def order : Fin 1 × Bool ≃ Fin 2 where
  toFun p := if p.2 then 1 else 0
  invFun j := (0,if j = 0 then false else true)
  left_inv := by
    rintro ⟨i,b⟩
    fin_cases i
    cases b <;> rfl
  right_inv := by intro j; fin_cases j <;> rfl


theorem projected_bound (h : Inputs V D' H x) :
    |projected μ V k| ≤ ∫ z, ‖weighted x k (tensor μ V x) z‖ := by
  rw [projected_eq k h]
  refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans_eq ?_)
  let F := MeasurableEquiv.piCongrLeft (fun _ : Fin 1 × Bool => UnitTorus) order.symm
  let D := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => UnitTorus)
  have he := volume_measurePreserving_piCongrLeft (fun _ : Fin 1 × Bool => UnitTorus) order.symm
  have hd : MeasurePreserving D volume ρ :=
    measurePreserving_piFinTwo (fun _ : Fin 2 => (volume : Measure UnitTorus))
  have hi : MeasurePreserving (D.symm.trans F) ρ volume := he.comp (hd.symm D)
  rw [← hi.integral_comp']
  apply integral_congr_ae
  filter_upwards with p
  have hd' : D.symm.trans F p = ends p := by
    funext ⟨i,b⟩
    fin_cases i
    cases b <;> rfl
  simp only [Function.comp_apply,mean_eq,hd']
  rfl

end Projection

end Critical.TwoLoop.Physical
