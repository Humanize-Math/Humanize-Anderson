import PaperAlignment.VaryCrossTwinEnds
import Critical.TransitArcMeasuredEntry
import Critical.TransitArcFast

/-! Initial closeness for arbitrary common bare couplings and matrices. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body
open Trajectory (Rules Chart)
open Trajectory.Chart Trajectory.Body.Link LinearFlow Gauge
namespace Batch
open MatrixStart
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {f : VaryEndpoint.Frame} {b : MassBox φ}
  {A H R T D κ γ : ℝ} {k j : ℕ} {r : Rules} {p : Walk W m B f b k}
  {F : ℝ → State → Fast} {x y : ℝ} {V K δ : ℝ}

theorem twin_close (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (B J V : ℝ) (r : Rules)
    (hK : 1 ≤ K) (hδ : 0 < δ) (hk : 0 < κ) :
    ∀ᶠ j in atTop, ∀ {F : ℝ → State → Fast} {D M : ℝ} {a z : State} {w y : Record.Box},
      MeasuredInterval W φ m B J V r F j D K δ κ →
      TwinEntry W φ m B J V (scale j) κ F →
      Ends (d.s.β/2) D j w y → M ∈ Icc (scale j/2) (4*scale j) →
      a.2 = z.2 →
      Recorded W φ m B J V M a → Recorded W φ m B J V M z →
      Recorded W φ m B J V (scale j) (state j w) →
      Recorded W φ m B J V (scale j) (state j y) →
      dist (F (scale j) (state j w)) (F M a) ≤ 2*allowance κ (scale j) →
      dist (F (scale j) (state j y)) (F M z) ≤ 2*allowance κ (scale j) →
      FastClose κ j w y := by
  filter_upwards [LinearFlow.Line.initial hK hδ hk] with j hfirst
  intro F D M a z w y ht hentry hends hM he ha₀ hz₀ ha₁ hz₁ ha₂ hz₂
  obtain ⟨u,v,hu,hv,hs⟩ := ht.lower w y hends ha₁ hz₁
  have he' := hentry M hM z a hz₀ ha₀ he.symm
  have h₁ := (dist_triangle _ _ _).trans (add_le_add hu ha₂)
  have h₂ := (dist_triangle _ _ _).trans (add_le_add hv hz₂)
  have h₃ := (dist_triangle _ _ _).trans (add_le_add h₂ he')
  have hh : Real.exp (-(8*(24*κ))*scale j) ≤ Real.exp (-(4*κ)*scale j) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by linarith only [hk]) (scale_pos j).le)
  refine hfirst (hs κ) (v:=F M a) ?_ ?_
  · rw [← dist_eq_norm]
    exact h₁.trans (by unfold allowance; linarith only [hh,Real.exp_pos (-(4*κ)*scale j)])
  rw [← dist_eq_norm]
  exact h₃.trans (by unfold allowance; linarith only [hh,Real.exp_pos (-(4*κ)*scale j)])

end Batch
end Critical.Shield.Method.Vary
