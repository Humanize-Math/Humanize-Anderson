import Critical.AlarmBridgeRayRead

/-! A moving terminal mass test on a rectangle. Its finite-cutoff
regularity and a definite lower bound on the constant column are
automatic. The remaining small derivative error is a scalar feedback
of the actual screened resolvents. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmBridgeRaySlopeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


variable {l r R C : ℝ} {f : ℝ × ℝ → State}

private theorem variance_small (b : MassRay W φ m B N) (hn : 0 < N)
    (hu : b.p.i.strength ≤ 2*Real.pi) :
    b.p.i.variance ≤ (2*Real.pi)^2/N := by
  change (b.p.i.strength / Real.sqrt b.p.i.length)^2 ≤ _
  rw [b.p.size.length,div_pow,Real.sq_sqrt hn.le]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ b.p.i.coupling_pos.le hu 2) hn.le

def feedback (norms : Collar.normalized m) (x : State) (hx : Trajectory.Body.Safe β J N x)
    (c : ℝ) : Prop :=
  ((s.massRay hx).slice norms).response.responsive (Seed.product P : Measure (ℕ → Ω))
    (MassRay.factor β N) c

theorem mass_motion (norms : Collar.normalized m) (ho : l ≤ r)
    (hs : ∀ a ∈ Rect l r, Trajectory.Body.Safe β J N (f a))
    (hm : ∀ t c : ℝ, f (t,c) = (c,(f (t,l)).2))
    (hR : 0 < R) (hn : (2*Real.pi)^2 ≤ N) (hr : 2*R*(2*Real.pi)^2 ≤ N)
    (hc : 0 ≤ C)
    (hC : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1, ∀ c ∈ Icc l r,
      |s.terminalTest f t c - s.terminalTest f u c| ≤ C * |t-u|)
    (hb : ∀ t : ℝ, ∀ ht : t ∈ Icc (0:ℝ) 1, ∀ᵐ c : ℝ, c ∈ Ioo l r →
      Interior (s.sample (f (t,c))) P R (s.terminalTest f t c) → |s.terminalTest f t c| < R →
      s.feedback norms (f (t,l)) (hs (t,l) ⟨ht,left_mem_Icc.mpr ho⟩) c) :
    s.Motion f l r R (MassRay.price β N/8) C := by
  have ht := RealAxis.HeatSymbol.time_pos (β*N)
  have he (t : ℝ) (hz : t ∈ Icc (0:ℝ) 1) (c : ℝ) (h : c ∈ Icc l r) :
      let b := s.massRay (hs (t,l) ⟨hz,left_mem_Icc.mpr ho⟩)
      s.terminalTest f t c = MassRay.price β N / b.p.i.variance * b.observation norms c := by
    intro b
    have hu := (hs (t,c) ⟨hz,h⟩).mass
    rw [hm t c] at hu
    rw [terminalTest,hm t c]
    exact s.ray_read norms (hs (t,l) ⟨hz,left_mem_Icc.mpr ho⟩) hu
  let μ : Measure (ℕ → Ω) := Seed.product P
  let k := MassRay.factor β N
  refine ⟨div_pos ht (by norm_num),hc,?_,hC,?_⟩
  · intro t h
    let b := s.massRay (hs (t,l) ⟨h,left_mem_Icc.mpr ho⟩)
    exact (b.slice norms).response.on_segment μ k (he t h)
  intro t h
  let b := s.massRay (hs (t,l) ⟨h,left_mem_Icc.mpr ho⟩)
  have hq := variance_small b s.pos b.p.size.strength
  have hq' := hq.trans ((div_le_one s.pos).mpr hn)
  have hu : 2*R*b.p.i.variance ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hq (by positivity)).trans ?_
    rw [← mul_div_assoc]
    exact (div_le_one s.pos).mpr hr
  have hk : 0 < k := cutoffGreenSymbol_pos ht zero_lt_one
  have hk' : k ≤ MassRay.price β N := cutoffGreenSymbol_le_time zero_lt_one
  have hd := (b.slice norms).response.negative μ hk hk' b.p.i.variance_pos hq' hu (he t h)
  filter_upwards [hd,hb t h] with c h₁ h₂
  exact fun hi hi' h₃ => h₁ hi h₃ (h₂ hi hi' h₃)

end Gauge
end Critical.Shield.Method.Vary

