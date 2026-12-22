import Critical.TransitArcNominalSafe

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance stripNominalRateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {j : ℕ} {A A' : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

open Trajectory (StripChain)
variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}
  {F : ℝ → State → Fast} {M N H V : ℝ}

open Trajectory (Slot StripField activeStrip NearLip Ray direction)
local notation "Input" => ℝ × State × State


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Modes4" => Grid 4 → (ℕ → Ω) → ℝ
variable {n : ℕ} {w : Input} {a b : ℝ} {C E : ℝ}

variable {γ₁ : ℝ} {q₁ : Plan γ₁} {e₁ : Method q₁.setup}
variable {h : StripRange W φ m B J γ N}
local notation "Point" => StripPoint W φ m B J V N


def NominalSigned (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (B J γ N R κ : ℝ) : Prop :=
  ∀ {M : ℝ}, M ∈ Icc (N/2) (4*N) → ∀ (z : Station W φ m B γ N ⌊M⌋₊)
    {x : State}, Trajectory.Body.Safe (d.s.β/2) J M x →
    (∀ g : Gauge W φ m.half B M, Through (g.sample x) P (-γ*N) R) →
    ∀ hw : z.gauge.Room (-M,x,0), z.shot.HarmonicSigned hw massVector (massSpeed κ N)

def NominalRate (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (B J γ N R κ : ℝ) : Prop :=
  ∀ {M : ℝ}, M ∈ Icc (N/2) (4*N) → ∀ (z : Station W φ m B γ N ⌊M⌋₊)
    {x : State}, Trajectory.Body.Safe (d.s.β/2) J M x →
    (∀ g : Gauge W φ m.half B M, Through (g.sample x) P (-γ*N) R) →
    Meter.LowRate ν₀ N z.modes (-M,x,0) massVector (signedPrice κ N)

theorem nominal_rate (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (B J R : ℝ)
    (hγ : 0 < γ) (hu : γ ≤ 1/4) (hk : 0 < κ) (hk' : 609*κ ≤ 1) :
    ∀ᶠ N in atTop, NominalSafe W φ m B J γ N R → NominalSigned W φ m B J γ N R κ →
      NominalRate W φ m B J γ N R κ := by
  obtain ⟨U,hU⟩ := eventually_atTop.mp (Gauge.account W φ m.half B)
  filter_upwards [eventually_ge_atTop (6:ℝ),eventually_ge_atTop (3*U),
    mass_budget hk hk',strip_time hγ (half_pos (half_pos s.beta))]
    with N hn hn' he ht hs hd M hm z x hx hh
  have hp : 0 < N := by linarith only [hn]
  have hl := (nominal_range hn hm).1
  have h₂ : -(⌊M⌋₊:ℝ) ≤ -γ*N := by
    linarith only [hl,mul_le_mul_of_nonneg_right hu hp.le,hp]
  have ha := hU _ (show U ≤ (⌊M⌋₊:ℝ) by linarith only [hn',hl]) z.gauge
  have hv : ‖massVector‖ ≤ Real.exp (10*(⌊M⌋₊:ℝ)) := by
    rw [massVector_norm,Real.one_le_exp_iff]
    positivity
  obtain ⟨hw,hr⟩ := hs hm z (w:=(-M,x,0)) (neg_neg M).symm hx
  have hh' := z.shot.harmonic_pass hw.self_of_nhds ha h₂ ht hw hv
    (hr hh hw.self_of_nhds) (hd hm z hx hh hw.self_of_nhds)
    (by linarith only [hn] : 1 ≤ N) (he hl)
  exact hh'.rate hw hp (Real.exp_pos _)

theorem third_price (hb : 40*d.s.β ≤ κ) (hp : 0 < d.s.β) (hk : 0 < κ) :
    ∀ᶠ N in atTop, ∀ {t a b : ℝ}, t ≤ 4*N → |b-a| ≤ Real.exp (5*d.s.β*t) →
      (b-a)*signedPrice κ N ≤ modePrice κ N/3 := by
  filter_upwards [eventually_ge_atTop (4/κ),eventually_gt_atTop (0:ℝ)]
    with N hN hn t a b ht ha
  have h₀ : (3:ℝ) ≤ Real.exp (κ/2*N) := by
    linarith only [Real.add_one_le_exp (κ/2*N),(div_le_iff₀ hk).mp hN]
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 3)]
  unfold signedPrice modePrice
  refine (mul_le_mul (mul_le_mul_of_nonneg_right ((le_abs_self _).trans ha)
    (Real.exp_pos _).le) h₀ (by norm_num) (by positivity)).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hb hn.le,
    mul_le_mul_of_nonneg_left ht hp.le]

end Batch
end Critical.Shield.Method.Vary
