import Critical.ResetFixed
import Critical.FastEntry

noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 460000

variable {Ω : Type} [MeasurableSpace Ω] {δ ε t x u g L : ℝ} {G₀ : KineticMatrix}
  (y z : Contact Ω δ)


open LinearFlow
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

variable (ha : Screen.Near y.a δ) (hd : δ ≤ 1)

private theorem alter {U : Type} [AddCommGroup U] (a b c d : U) :
    a + c + d = a + b + d + c - b := by abel

include ha hd in
theorem fixed_trial_mode (he : y.a = z.a) (hs : y.s = z.s) (f : H) (ω : Ω) :
    (⟪f,y.fixedG ω f⟫_ℂ).re - (⟪f,z.fixedG ω f⟫_ℂ).re ≤
      (⟪y.fixedG ω f,z.b.V ω (y.fixedG ω f)⟫_ℂ).re -
        (⟪y.fixedG ω f,y.b.V ω (y.fixedG ω f)⟫_ℂ).re := by
  let u : UnitTorusDomain := ⟨y.fixedG ω f,(y.fixed_spec ha hd ω).1.inDomain f⟩
  have hu : y.fixedOp ω u = f := (y.fixed_spec ha hd ω).1.apply_inverse _
  have ht : z.fixedOp ω u = f + z.b.V ω (u:UnitTorusL2) - y.b.V ω (u:UnitTorusL2) := by
    calc
      _ = y.fixedOp ω u + z.b.V ω (u:UnitTorusL2) - y.b.V ω (u:UnitTorusL2) := by
        rw [fixedOp,fixedOp,screened_apply,screened_apply,Sample.apply,Sample.apply,y.principal,
          z.principal,he,hs]
        exact alter _ _ _ _
      _ = _ := by rw [hu]
  have h := z.fixed_trial (he ▸ ha) hd ω f u
  rw [ht,inner_sub_left,inner_add_left,z.b.symm,y.b.symm,Complex.sub_re,Complex.add_re] at h
  change 2*(⟪f,y.fixedG ω f⟫_ℂ).re - ((⟪f,y.fixedG ω f⟫_ℂ).re +
    (⟪y.fixedG ω f,z.b.V ω (y.fixedG ω f)⟫_ℂ).re -
    (⟪y.fixedG ω f,y.b.V ω (y.fixedG ω f)⟫_ℂ).re) ≤ _ at h
  linarith


theorem marked_energy (f : H) (p : ℝ) (G V : Op) :
    (⟪Meter.marked f p G,V (Meter.marked f p G)⟫_ℂ).re =
      p^2*(⟪G f,V (G f)⟫_ℂ).re := by
  rw [Meter.marked,map_smul,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul]
  ring

include ha hd in
theorem fixed_diagonal_upper (he : y.a = z.a) (hs : y.s = z.s)
    (f : H) (p : ℝ) (ω : Ω) :
    let v := Meter.marked f p (y.fixedG ω)
    Meter.diagonal f p (y.fixedG ω) - Meter.diagonal f p (z.fixedG ω) ≤
      (⟪v,z.b.V ω v⟫_ℂ).re - (⟪v,y.b.V ω v⟫_ℂ).re := by
  dsimp only
  rw [marked_energy,marked_energy,Meter.diagonal,Meter.diagonal,
    sub_sub_sub_cancel_right,← mul_sub,← mul_sub]
  exact mul_le_mul_of_nonneg_left (y.fixed_trial_mode z ha hd he hs f ω) (sq_nonneg _)

end Critical.Trajectory.FirstContact.Contact
