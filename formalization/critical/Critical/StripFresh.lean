import Critical.StripMass

/-! Margins for the auxiliary strength and mass inequalities. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

theorem Gauge.strength_open (s : Gauge W φ m B N) (hx : Trajectory.Body.Safe β J N x)
    (hh : |2*Real.pi^2/(s.sample x).i.variance-N| ≤ N/8) :
    x.2.1 * Real.sqrt N ∈ Ioo Real.pi (2*Real.pi) := by
  have he : (s.sample x).i.variance = x.2.1^2 :=
    congrArg (·^2) (values s.pos x hx.toInside).2.1
  have hv := (s.sample x).i.variance_pos
  rw [he] at hv hh
  have h₀ := (le_div_iff₀ hv).mp (show 7*N/8 ≤ 2*Real.pi^2/x.2.1^2 by
    linarith only [(abs_le.mp hh).1])
  have h₁ := (div_le_iff₀ hv).mp (show 2*Real.pi^2/x.2.1^2 ≤ 9*N/8 by
    linarith only [(abs_le.mp hh).2])
  have hp := Real.pi_pos
  have hg := hp.trans_le hx.strength.1
  constructor
  · apply (sq_lt_sq₀ hp.le hg.le).mp
    rw [mul_pow,Real.sq_sqrt s.pos.le]
    linarith only [h₁,sq_pos_of_pos hp]
  apply (sq_lt_sq₀ hg.le (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt s.pos.le]
  linarith only [h₀,sq_pos_of_pos hp]

theorem mass_open (hJ : 0 < J) (hn : 64*J < N) (hp : 0 < N)
    (h : Trajectory.Body.Safe β J N x) : |x.1| < 2*Real.exp (2*N) := by
  have hu := pow_le_pow_left₀ (Real.pi_pos.le.trans h.strength.1) h.strength.2 2
  rw [mul_pow,Real.sq_sqrt hp.le] at hu
  have hv : x.2.1^2*N ≤ 64 := hu.trans ((pow_le_pow_left₀ (by positivity)
    (show 2*Real.pi ≤ 8 by linarith only [Real.pi_le_four]) 2).trans (by norm_num))
  have hg : J*x.2.1^2 ≤ 1 := by
    apply le_of_mul_le_mul_right _ hp
    rw [mul_assoc,one_mul]
    linarith only [mul_le_mul_of_nonneg_left hv hJ.le,hn]
  have hh := h.bound.trans_le (div_le_div_of_nonneg_right hg (sq_nonneg _))
  rw [one_div,← Real.exp_nat_mul,← Real.exp_neg, Nat.cast_ofNat, mul_neg,neg_neg] at hh
  have h₀ := abs_add_le (x.1-1) 1
  rw [sub_add_cancel,abs_one] at h₀
  linarith only [h₀,hh,Real.add_one_le_exp (2*N),hp]

end Critical.Shield.Method.Vary
