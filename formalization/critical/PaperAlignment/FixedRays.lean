import PaperAlignment.FixedLipschitz

/-! A bound in physical coordinates for a matrix held identical on
the two sides of the physical difference quotient. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {a : Course (Space Ω) m}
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


variable {g : Gauge W φ m B A} {w u : Input} {b : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)



open Trajectory (Ray)

def FixedReadings (g : Gauge W φ m B A) (N : ℝ) (w v : Input) (b : State) (E : ℝ) :=
  (NearLip (fun x => g.frozenClock N x b) w ∧ Ray (fun x => g.frozenClock N x b) w v E) ∧
  ∀ i j, NearLip (fun x => g.frozenMatrix N x b i j) w ∧
    Ray (fun x => g.frozenMatrix N x b i j) w v E

theorem FixedModes.rays (s : g.FixedModes N w b)
    {v : Input} {ε Y : ℝ} (hn : 0 < N)
    (hg : matrixCube (g.frozenMatrix N w b) (1/64))
    (hl : 1/(8*N) ≤ g.frozenVar N w b)
    (hs : ∀ᶠ u in 𝓝[>] (0:ℝ),
      (∀ i j, |g.frozenMatrix N (w+u • v) b i j - g.frozenMatrix N w b i j| ≤
        4*(2*ε)*u) ∧ |g.frozenVar N (w+u • v) b - g.frozenVar N w b| ≤ 3*(2*ε)*u)
    (h₁ : 4*ε ≤ Y) (h₂ : (36*(4*ε)*(16*N)+2*(3*ε)*(16*N)^2)/d₀ ≤ Y) :
    g.FixedReadings N w v b (2*Y) := by
  have hp := lt_of_lt_of_le (by positivity : 0 < 1 / (8*N)) hl
  constructor
  · refine ⟨s.clock hp hg,?_⟩
    intro r hr
    have hc : Tendsto (fun u:ℝ => w+u • v) (𝓝 0) (𝓝 w) := by
      simpa using (continuous_const.add (continuous_id.smul continuous_const) :
        Continuous (fun u:ℝ => w+u • v)).tendsto 0
    have hx : 1/(16*N) < g.frozenVar N w b :=
      (one_div_lt_one_div_of_lt (by positivity) (by linarith)).trans_le hl
    have hf : ∀ᶠ u in 𝓝 (0:ℝ), 4*(2*ε)*u ≤ 1/64 :=
      (continuous_const.mul continuous_id).continuousAt.eventually (ge_mem_nhds
        (show 4*(2*ε)*id (0:ℝ) < 1/64 by norm_num))
    filter_upwards [hs,(hf.and ((s.variance.continuousAt.tendsto.comp hc).eventually
        (le_mem_nhds hx))).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with u hu hf hu₀
    have hG : matrixCube (g.frozenMatrix N w b) (1/32) :=
      fun i j => (hg i j).trans (by norm_num)
    rw [Real.dist_eq]
    refine (clock_lipschitz (Q:=g.frozenMatrix N (w+u • v) b)
      hG hf.1 hu.1 (by positivity : 0 < 16*N) hf.2 hx.le hu.2).trans ?_
    have ht : 0 < u := hu₀
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left h₂
        (show (0:ℝ) ≤ 2 by norm_num)).trans hr.le) ht.le)
  intro i j
  refine ⟨s.entry i j,?_⟩
  intro r hr
  filter_upwards [hs,self_mem_nhdsWithin] with u hu ht
  rw [Real.dist_eq]
  exact (hu.1 i j).trans (mul_le_mul_of_nonneg_right (by linarith only [h₁,hr])
    (show 0 < u from ht).le)

end Gauge
end Critical.Shield.Method.Vary
