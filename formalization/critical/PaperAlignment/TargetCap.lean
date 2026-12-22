import PaperAlignment.TargetMargin

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance targetCapInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable {s : Gauge W φ m B N} {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


variable {A R l r : ℝ} {f : ℝ × ℝ → State}
variable {a : Course (Space Ω) m} {θ S : ℝ}

def Capped (v : Gauge W φ m B N) (R : ℝ) (x : State) : Prop :=
  |x.1| ≤ 2*Real.exp (2*N) ∧ HeightCap (v.sample x) P R

theorem Capped.interior (h : s.Capped R x) (hR : 0 < R)
    (hx : CouplingMatrix β N x) (hb : β ≤ 1) (hl : 65536 ≤ N)
    (he : 2*(φ.radius+3) < Real.exp N) (hj : massPrice φ B R < J)
    (ha : 5*R ≤ A)
    (hd : ∀ x : State, Trajectory.Body.Safe β J N x → RadialBound (s.sample x) P S A) :
    Trajectory.Body.Safe β J N x ∧
    MeanPath.Interior (s.sample x) P R (s.lastHeight x / x.2.1^2) := by
  have hm : MassInput β N x := ⟨hx.1,h.1,hx.2⟩
  have hh : HeightCap (s.sample x) P (5*R) := fun i hi t ht =>
    (h.2 i hi t ht).trans_le (mul_le_mul_of_nonneg_right (by linarith only [hR])
      (s.sample x).i.variance_pos.le)
  have hs := hm.safe hb hl he hj (le_refl N)
    (v:=s) (fun i hi t ht _ => (hh i hi t ht).le)
  refine ⟨hs,(hd x hs _ _ (hh.stop ha)).1,?_,hh⟩
  rw [s.last_eq hs.toInside,mul_div_cancel_left₀ _ (sq_pos_of_pos hx.1).ne']

theorem Capped.terminal (h : s.Capped R x) (hi : Inside N x) :
    |s.lastHeight x| < R*x.2.1^2 := by
  have hb := h.2 _ le_rfl _ ((s.sample x).r.arc_left _)
  have hv : (s.sample x).i.variance = x.2.1^2 :=
    congrArg (·^2) (values s.pos x hi).2.1
  have hp := (s.sample x).i.variance_pos
  rw [hv] at hp
  rw [s.last_eq hi,terminalValue,hv,mul_div_cancel₀ _ hp.ne']
  rwa [hv] at hb

end Gauge
end Critical.Shield.Method.Vary
