import Critical.ClockProfileBackwardBudget

/-! Zero-mode jump read from the first cumulant after heat smoothing. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 180000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)




variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}



open Shield.Alarm.Mass.Force
namespace Projection
variable {x : ℝ} 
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

variable {U E : Z → UnitTorusOperator}

theorem zero_change (h : Inputs V D' H x) (h' : Inputs U E H x) :
    |mode μ V 0 - mode μ U 0| ≤
      ∫ z : Ends (Fin 1), ‖tensor μ V x z-tensor μ U x z‖ := by
  rw [observed 0 h,observed 0 h',← Complex.sub_re,← integral_sub
    (check_mean h (read_cont 0 x)) (check_mean h' (read_cont 0 x))]
  simp only [read_zero,one_mul]
  let F := MeasurableEquiv.piCongrLeft (fun _ : Fin 1 × Bool => UnitTorus) order.symm
  let D := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => UnitTorus)
  have he := volume_measurePreserving_piCongrLeft (fun _ : Fin 1 × Bool => UnitTorus) order.symm
  have hd : MeasurePreserving D volume ρ :=
    measurePreserving_piFinTwo (fun _ : Fin 2 => (volume : Measure UnitTorus))
  have hi : MeasurePreserving (D.symm.trans F) ρ volume := he.comp (hd.symm D)
  refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans_eq ?_)
  rw [← hi.integral_comp']
  apply integral_congr_ae
  filter_upwards with p
  have hd' : D.symm.trans F p = ends p := by
    funext ⟨i,b⟩
    fin_cases i
    cases b <;> rfl
  simp only [Function.comp_apply,mean_eq,hd']

theorem zero_price (h : Inputs V D' H x) (h' : Inputs U E H x)
    (hu : (∫ z : Ends (Fin 1), ‖tensor μ V x z-tensor μ U x z‖)*radiusTime x ≤ a) :
    |ground x*mode μ V 0 - ground x*mode μ U 0| ≤ a := by
  have he := Mass.pos x
  rw [← mul_sub,abs_mul,ground,abs_of_pos (by positivity),mul_comm]
  exact (mul_le_mul (zero_change h h') (mul_le_of_le_one_right he.le
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr he.le))) (by positivity)
    (integral_nonneg (fun _ => norm_nonneg _))).trans hu

end Projection

end Critical.TwoLoop.Physical
