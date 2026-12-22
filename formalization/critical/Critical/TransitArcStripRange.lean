import Critical.TransitArcStation

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance readyArcFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

structure StripRange (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (B J γ N : ℝ) : Prop where
  large : 6 ≤ N
  sites : ∀ {n : ℕ}, N/3 ≤ (n:ℝ) → (n:ℝ) ≤ 4*N → Nonempty (Station W φ m B γ N n)
  room : ∀ {n : ℕ} {w : Input} {V M L a b : ℝ}, Visit W φ m B J V N M L n a b w →
    ∀ z : Station W φ m B γ N n, ∀ᶠ u in 𝓝 w, z.gauge.Room u

theorem strip_ranges (m : Method s.setup)
    (hg : ∀ᶠ A in atTop, Nonempty (Gauge W φ m.half B A))
    (hj : 0 < J) (hb : 2*d.s.β ≤ γ) (hu : γ ≤ 1/4) :
    ∀ᶠ N in atTop, StripRange W φ m B J γ N := by
  obtain ⟨A₀,h₀⟩ := eventually_atTop.mp (hg.and (Gauge.rooms_of_safe W φ m.half B J hg hj))
  filter_upwards [eventually_ge_atTop (6:ℝ),eventually_ge_atTop (3*A₀)] with N hn ha
  have hp : 0 < N := by linarith only [hn]
  refine ⟨hn,?_,?_⟩
  · intro n hl hr
    obtain ⟨g⟩ := (h₀ n (by linarith only [hl,ha])).1
    have h₁ : -(n:ℝ) ≤ -γ*N := by
      linarith only [hl,mul_le_mul_of_nonneg_right hu hp.le,hp]
    have h₂ : -γ*N ≤ -(d.s.β/2)*(n:ℝ) := by
      linarith only [mul_le_mul_of_nonneg_right hb hp.le,mul_le_mul_of_nonneg_left hr s.beta.le]
    exact ⟨g,g.strip_shot h₁ h₂⟩
  intro n w V M L a b hv z
  have h₁ := (hv.scale_range hn).1
  obtain ⟨_,_,hl,hr⟩ := hv.lengths
  exact (h₀ n (by linarith only [ha,h₁])).2 z.gauge hl
    (by simpa only [Nat.floor_natCast] using hr) hv.current.safe

def modePrice (κ N : ℝ) := Real.exp (-(201*κ)*N)

theorem mode_budget (hk : 0 < κ) (C : ℝ) :
    ∀ᶠ N in atTop, N*C*modePrice κ N ≤ localPrice κ N := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(1:ℕ)) κ hk).const_mul C
  simp only [Real.rpow_natCast,pow_one,mul_zero] at ht
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one)] with N he
  unfold modePrice localPrice
  rw [show -(201*κ)*N = -κ*N + -(200*κ)*N by ring,Real.exp_add]
  exact (show N*C*(Real.exp (-κ*N)*Real.exp (-(200*κ)*N)) =
      C*(N*Real.exp (-κ*N))*Real.exp (-(200*κ)*N) by ring).trans_le
    ((mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans_eq (one_mul _))

end Batch
end Critical.Shield.Method.Vary
