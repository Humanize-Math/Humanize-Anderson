import Critical.TransitArcRawBand
import Critical.TransitArcMassComparison
import Critical.TransitArcSensorWindows

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcExactPointInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



variable {J' : ℝ} {x y : State} {g : Gauge W φ e₁ B M}

def CanonicalBand (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (B J V γ N D : ℝ) : Prop :=
  ∀ {M : ℝ}, M ∈ Icc (N/2) (4*N) → ∀ {x : State},
    GateState W φ m B J V (2*M) M x → ∀ z : Station W φ m B γ N ⌊M⌋₊,
      Meter.RawBand D (Meter.raw ν₀ N 0 (z.modes (-M,x,0)))

def SensorPairs (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (B J V γ N : ℝ)
    (g : Gauge W φ e₁ B M) (J' R E : ℝ) : Prop :=
  ∀ {x y : State}, GateState W φ m B J V (2*M) M x →
    Trajectory.Body.Safe γ₁ J' M y → MeanPath.Interior (g.sample y) P R 0 →
    x.2 = y.2 → ∀ z : Station W φ m B γ N ⌊M⌋₊,
      ∃ c : ℝ, Meter.PairedModes ν₀ N
        (Meter.ordinary (g.finalPhase y) g.acquisition 0) (z.modes (-M,x,0)) E c

structure BandSize (D κ N : ℝ) : Prop where
  range : Meter.WithinBand D (modePrice κ N/3)
  size : D ≤ N
  small : modePrice κ N/3 ≤ 1

theorem band_size (hd : 0 < D) (hk : 0 < κ) :
    ∀ᶠ N in atTop, BandSize D κ N := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(0:ℕ)) (201*κ) (by positivity)
  simp only [Nat.cast_zero,Real.rpow_zero,one_mul] at ht
  have he : Tendsto (fun N => modePrice κ N/3) atTop (𝓝 0) := by
    simpa only [zero_div] using ht.div_const 3
  filter_upwards [he.eventually (gt_mem_nhds (one_div_pos.mpr hd)),
    he.eventually (gt_mem_nhds (half_pos hd)),he.eventually (gt_mem_nhds (half_pos Meter.radius_pos)),
    eventually_ge_atTop D,he.eventually (ge_mem_nhds zero_lt_one)] with N h₁ h₂ h₃ h₄ h₅
  exact ⟨⟨hd,h₁,h₂,h₃⟩,h₄,h₅⟩

theorem sensor_pair_change (hc : SensorSafe W φ e₁ B R T A J' M)
    (hb : d.s.β/2 ≤ γ₁) (hf : CanonicalBand W φ m B J V γ N D)
    (hp : SensorPairs W φ m B J V γ N g J' R (modePrice κ N/3))
    (hd : BandSize D κ N) (hn : 1 ≤ N) (hm : M ∈ Icc (N/2) (4*N))
    (hx : GateState W φ m B J V (2*M) M x) (z : Station W φ m B γ N ⌊M⌋₊) :
    Meter.raw ν₀ N 0 (sensorModes g R T A x) ∈ Meter.box D ∧
    Meter.LowChange ν₀ N (z.modes (-M,x,0)) (sensorModes g R T A x) (modePrice κ N/3) := by
  obtain ⟨hy,hi,hl⟩ := hc g hb hx.safe
  obtain ⟨c,he⟩ := hp hx hy hi rfl z
  have hr := hf hm hx z
  have hs := he.change hn hd.size (div_pos (Real.exp_pos _) (by norm_num)) hd.small
    (hl 0) (z.shot.harmonic_lp 0 _) (hr.box_mem hd.range.pos)
  exact ⟨interior_subset (hs.interior_band (zero_lt_one.trans_le hn) hd.range hr),hs.symm⟩

end Batch
end Critical.Shield.Method.Vary
