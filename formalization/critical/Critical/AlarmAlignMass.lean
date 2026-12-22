import Critical.AlarmAlignTransfer
import Critical.AlarmAlignBase
import Critical.StripMass

/-! Continuation with just the known matrix and variance clock windows.
The bound on the initial mass is itself obtained in the continuation,
by evaluating the closed tests at the first face. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmAlignMassInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


variable {R : ℝ} {f : ℝ → State} {s}

theorem Works.extend_free (h : s.Works (J+1) R)
    (hj : massPrice φ B R < J) (he : 2*(φ.radius+3) < Real.exp N)
    (hf : ContinuousOn f (Icc 0 1))
    (hi : ∀ t ∈ Icc (0:ℝ) 1, Inside N (f t))
    (hc : ∀ t ∈ Icc (0:ℝ) 1, |Trajectory.Body.clock (f t)/N-1| ≤ 2*β/1000)
    (hk : ∀ t ∈ Icc (0:ℝ) 1, ‖kinetic (f t)‖ ≤ 1/Real.sqrt N)
    (hs₀ : Trajectory.Body.Safe β J N (f 0))
    (h₀ : s.AtBase R (f 0))
    (hm : ∀ t ∈ Icc (0:ℝ) 1, Trajectory.Body.Safe β (J+1) N (f t) →
      Real.exp (-β*N)^2 * |s.mark (f t)-s.mark (f 0)| ≤ R/4*(s.sample (f t)).i.variance) :
    Half.Small P (2*R) (s.sample (f 1)) := by
  let T (u : ℝ) := |(f u).1-1| - J*(f u).2.1^2/(Real.exp (-N))^2
  have ht : ContinuousOn (fun p : ℝ × Unit => T p.1) (Icc 0 1 ×ˢ univ) := by
    have h₁ : ContinuousOn T (Icc 0 1) :=
      (hf.fst.sub continuousOn_const).abs.sub
        ((continuousOn_const.mul (hf.snd.fst.pow 2)).div_const _)
    exact h₁.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hloose (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (hu' : T u ≤ 0) : Loose β J N (f u) :=
    ⟨hi _ hu,sub_nonpos.mp hu',hc _ hu,hk _ hu⟩
  have hfree (t : ℝ) (zt : t ∈ Icc (0:ℝ) 1) (hClosed : ∀ u ∈ Icc (0:ℝ) t, T u ≤ 0) :
      Through (s.sample (f t)) P (-β*N) R ∧ Half.Small P (2*R) (s.sample (f t)) := by
    let g (u : ℝ) := f (min u t)
    have hz (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : min u t ∈ Icc (0:ℝ) 1 :=
      ⟨le_min hu.1 zt.1,(min_le_left _ _).trans hu.2⟩
    have hg : ContinuousOn g (Icc 0 1) :=
      hf.comp (continuous_id.min continuous_const).continuousOn hz
    have hg₀ : g 0 = f 0 := congrArg f (min_eq_left zt.1)
    have hg₁ : g 1 = f t := congrArg f (min_eq_right zt.2)
    have hsafe (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
        Trajectory.Body.Safe β (J+1) N (g u) := by
      have hl := hloose _ (hz u hu) (hClosed _ ⟨(hz u hu).1,min_le_right _ _⟩)
      refine ⟨hl.toInside,hl.bound.trans_lt ?_,hl.clock,hl.small⟩
      have hp : 0 < (f (min u t)).2.1 :=
        pos_of_mul_pos_left (Real.pi_pos.trans_le hl.strength.1) (Real.sqrt_nonneg _)
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
        (lt_add_one _) (sq_pos_of_pos hp)) (by positivity)
    have hstart : s.AtBase R (g 0) := hg₀.symm ▸ h₀
    rw [← hg₁]
    apply h.extend hg hsafe hstart.1 hstart.2 _ 1 (right_mem_Icc.mpr zero_le_one)
    intro u hu _
    rw [hg₀]
    exact hm _ (hz u hu) (hsafe u hu)
  have hfirst : T 0 ≤ 0 := sub_nonpos.mpr hs₀.bound.le
  have hfinal := Trajectory.no_exit_before zero_le_one _ ht (fun _ => hfirst)
    (fun t hz hcl _ => sub_neg.mpr
      (s.recover (hloose t hz (hcl t (right_mem_Icc.mpr hz.1) ())) he hj
        (hfree t hz (fun u hu => hcl _ hu ())).1 (s.final_face (f t))).bound)
  exact (hfree 1 (right_mem_Icc.mpr zero_le_one) (fun u hu => (hfinal _ hu ()).le)).2

end Gauge
end Critical.Shield.Method.Vary

