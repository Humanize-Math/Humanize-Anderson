import Critical.ClockProfileAverage

/-! The projected kinetic difference is one linear integral on the heat legs. -/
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
variable {x : ℝ} (k : Grid 4)
local notation "w" => Real.exp x
local notation "Edge" => UnitTorus × UnitTorus


local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {V D' : Z → UnitTorusOperator} {H : RealAxis.HeatSymbol} [IsProbabilityMeasure μ]
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))


def projected (μ : Measure Z) (V : Z → UnitTorusOperator) (k : Grid 4) :=
  mode μ V 0 - (mode μ V k+mode μ V (-k))/2

theorem projected_eq (h : Inputs V D' H x) :
    projected μ V k = (∫ p, test x k p*mean μ V x p ∂ρ).re := by
  have he (p : Edge) : test x k p*mean μ V x p =
      read x 0 p*mean μ V x p -
      (read x k p*mean μ V x p + read x (-k) p*mean μ V x p)/2 := by
    unfold test
    ring
  simp_rw [he]
  have h₀ := check_mean (μ := μ) h (read_cont 0 x)
  have h₁ := check_mean (μ := μ) h (read_cont k x)
  have h₂ := check_mean (μ := μ) h (read_cont (-k) x)
  have hs : Integrable (fun p => (read x k p*mean μ V x p + read x (-k) p*mean μ V x p)/2) ρ :=
    (h₁.add h₂).div_const _
  rw [integral_sub h₀ hs,integral_div,
    integral_add h₁ h₂,projected,observed 0 h,observed k h,observed (-k) h,
    Complex.sub_re,Complex.div_ofNat_re,Complex.add_re]

variable {U E : Z → UnitTorusOperator}

theorem projected_change (h : Inputs V D' H x) (h' : Inputs U E H x) :
    |projected μ V k-projected μ U k| ≤
      ∫ p, ‖test x k p * (mean μ V x p-mean μ U x p)‖ ∂ρ := by
  rw [projected_eq k h,projected_eq k h',← Complex.sub_re,← integral_sub
    (check_mean h (test_cont k x)) (check_mean h' (test_cont k x))]
  simp_rw [mul_sub]
  exact (Complex.abs_re_le_norm _).trans (norm_integral_le_integral_norm _)

def ends (p : Edge) : Ends (Fin 1) := fun i => if i.2 then p.2 else p.1

omit [IsProbabilityMeasure μ] in
theorem mean_eq (μ : Measure Z) (V : Z → UnitTorusOperator) (x : ℝ) (p : Edge) :
    mean μ V x p = tensor μ V x (ends p) := by
  unfold tensor physicalHeatCumulant
  rw [uvOrderedCumulant_fin_one]
  rfl

private def order : Fin 1 × Bool ≃ Fin 2 where
  toFun p := if p.2 then 1 else 0
  invFun j := (0,if j = 0 then false else true)
  left_inv := by
    rintro ⟨i,b⟩
    fin_cases i
    cases b <;> rfl
  right_inv := by intro j; fin_cases j <;> rfl

def weighted (x : ℝ) (k : Grid 4) (C : Ends (Fin 1) → ℂ) (z : Ends (Fin 1)) :=
  test x k (z (0,false),z (0,true))*C z

theorem weight_change (h : Inputs V D' H x) (h' : Inputs U E H x) :
    |projected μ V k-projected μ U k| ≤
      ∫ z, ‖weighted x k (fun y => tensor μ V x y-tensor μ U x y) z‖ := by
  let F := MeasurableEquiv.piCongrLeft (fun _ : Fin 1 × Bool => UnitTorus) order.symm
  let D := MeasurableEquiv.piFinTwo (fun _ : Fin 2 => UnitTorus)
  have he := volume_measurePreserving_piCongrLeft (fun _ : Fin 1 × Bool => UnitTorus) order.symm
  have hd : MeasurePreserving D volume ρ :=
    measurePreserving_piFinTwo (fun _ : Fin 2 => (volume : Measure UnitTorus))
  have hi : MeasurePreserving (D.symm.trans F) ρ volume := he.comp (hd.symm D)
  refine (projected_change k h h').trans_eq ?_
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
