import PaperAlignment.CommonSiteWindow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSiteRateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Reset LinearFlow LinearFlow.Meter
variable {c₀ : Contact (Space Ω) β}

theorem site_exponent {ε : ℝ} (he : 1/2 < ε) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ 1 < 2*ε*θ := by
  have hp : 0 < 2*ε := by linarith only [he]
  obtain ⟨θ,h₀,h₁⟩ := exists_between ((div_lt_iff₀ hp).mpr
    (by linarith only [he] : (1:ℝ) < 1*(2*ε)))
  exact ⟨θ,lt_trans (by positivity) h₀,h₁,by rw [mul_comm]; exact (div_lt_iff₀ hp).mp h₀⟩

theorem site_rate {ε θ : ℝ} (hθ : 1 < 2*ε*θ) (C : ℝ) :
    ∀ᶠ N : ℝ in atTop, ∀ {A : ℝ} {n : ℕ}, ⌊A⌋₊ = n → N ≤ A →
      C*((2*(n:ℝ)^(-ε))^θ)^2 ≤ 1/(48*N) := by
  let L := C*((2:ℝ)^θ)^2
  have h₀ := (tendsto_rpow_neg_atTop (sub_pos.mpr hθ)).const_mul L
  rw [mul_zero] at h₀
  obtain ⟨X,hX⟩ := eventually_atTop.mp (h₀.eventually (ge_mem_nhds
    (by norm_num : (0:ℝ) < 1/96)))
  filter_upwards [eventually_ge_atTop (X+1),eventually_ge_atTop (2:ℝ)] with N hN hn'
  intro A n hn ha
  have hu : A < (n:ℝ)+1 := by rw [←hn]; exact Nat.lt_floor_add_one _
  have hp : 0 < (n:ℝ) := by linarith only [ha,hu,hn']
  have hh : N ≤ 2*(n:ℝ) := by linarith only [ha,hu,hn']
  have hN' : 0 < N := by linarith only [hn']
  have hc : L*(n:ℝ)^(-(2*ε*θ-1)) ≤ 1/96 := hX n (by linarith only [ha,hu,hN])
  refine le_trans ?_ (one_div_le_one_div_of_le (by positivity)
    (show 48*N ≤ 96*(n:ℝ) by linarith only [hh]))
  rw [show (1:ℝ)/(96*(n:ℝ)) = 1/96/(n:ℝ) by ring,le_div_iff₀ hp]
  refine le_trans (le_of_eq ?_) hc
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Real.rpow_nonneg hp.le (-ε)),
    ←Real.rpow_mul hp.le,mul_pow,←Real.rpow_mul_natCast hp.le,
    show -(2*ε*θ-1) = ((-ε)*θ)*(↑(2:ℕ):ℝ)+1 by push_cast; ring,
    Real.rpow_add hp,Real.rpow_one]
  unfold L
  ring

end Gauge
end Critical.Shield.Method.Vary
