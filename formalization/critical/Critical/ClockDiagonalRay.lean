import Critical.ClockDiagonalChange
import Critical.ClockDiagonalRegular

/-! The drift-subtracted clock and all sixteen matrix entries along one ray. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance diagonalRayFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {L M R A u c y t : ℝ} 
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
   {v : Gauge W φ m B M}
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


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)



variable {ε Y : ℝ} {a : State}

private theorem correct {f : Input → ℝ} {F : ℝ → ℝ} {d : ℝ} (hf : F 0 = f w)
    (hd : HasDerivAt F d 0)
    (hs : ∀ᶠ u in 𝓝[>] (0:ℝ), |f (w+u • direction a)-F u| ≤ ε*u)
    (he : ε ≤ Y) : CorrectedRay f w a d Y := by
  intro c hc
  filter_upwards [hs,Trajectory.tangent_error hd (sub_pos.mpr (he.trans_lt hc))] with u hu hv
  rw [Real.dist_eq,hf,sub_zero,smul_eq_mul] at hv
  rw [← sub_add_eq_sub_sub]
  exact (abs_sub_le _ (F u) _).trans ((add_le_add hu hv).trans_eq (by ring))

namespace DiagonalSite
variable (s : g.DiagonalSite N w) (hn : 0 < N) (ht : -w.1 < (⌊A⌋₊:ℝ)+1)
include s hn ht

private theorem controls (a : State) :
    ∀ᶠ u in 𝓝 (0:ℝ),
      1/(16*N) ≤ g.scanVar (-(w+u • direction a).1) (w+u • direction a).2.1 (-N/100) ∧
      1/(16*N) ≤ g.frozenVar N w (w.2.1+u • a) ∧
      matrixCube (g.frozenMatrix N w (w.2.1+u • a)) (1/32) := by
  obtain ⟨hc,hd⟩ := s.interior ht
  have hh : Tendsto (fun u:ℝ => w+u • direction a) (𝓝 0) (𝓝 w) := by
    simpa using (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous (fun u:ℝ => w+u • direction a)).tendsto 0
  have hl : 1/(16*N) < g.scanVar (-w.1) w.2.1 (-N/100) :=
    (one_div_lt_one_div_of_lt (by positivity) (by linarith)).trans_le s.lower
  have hl' : 1/(16*N) < g.frozenVar N w (w.2.1+(0:ℝ) • a) := by
    rw [zero_smul,add_zero,hd.variance]
    exact hl
  have h₁ := (s.modes.variance.continuousAt.tendsto.comp hh).eventually (le_mem_nhds hl)
  have h₂ := (hd.variance_deriv a).continuousAt.eventually (le_mem_nhds hl')
  refine (h₁.and (h₂.and (eventually_all.mpr fun i => eventually_all.mpr fun j => ?_)))
  have hb := (hd.matrix_deriv a i j).continuousAt
  filter_upwards [Metric.tendsto_nhds.mp hb.tendsto (1/64) (by norm_num)] with u hu
  rw [zero_smul,add_zero,hd.matrix,Real.dist_eq] at hu
  exact (abs_sub_le _ (g.scanMatrix (-w.1) w.2.1 (-N/100) i j) _).trans
    ((add_le_add hu.le (hc i j)).trans (by norm_num))

theorem rays
    (hs : ∀ᶠ u in 𝓝[>] (0:ℝ),
      (∀ i j, |g.movingEntry N i j (w+u • direction a) - g.frozenMatrix N w (w.2.1+u • a) i j| ≤
        4*ε*u) ∧
      |g.scanVar (-(w+u • direction a).1) (w+u • direction a).2.1 (-N/100) -
        g.frozenVar N w (w.2.1+u • a)| ≤ 3*ε*u)
    (h₁ : 4*ε ≤ Y) (h₂ : (36*(4*ε)*(16*N)+2*(3*ε)*(16*N)^2)/d₀ ≤ Y) :
    CorrectedRay (g.movingClock N) w a (g.clockShift N w a) Y ∧
    ∀ i j, CorrectedRay (g.movingEntry N i j) w a (g.matrixShift N w a i j) Y := by
  obtain ⟨_,hd⟩ := s.interior ht
  constructor
  · refine correct ?_ (hd.clock_deriv a) ?_ h₂
    · rw [zero_smul,add_zero,hd.clock];rfl
    have hh : ∀ᶠ u in 𝓝 (0:ℝ), 4*ε*u ≤ 1/64 :=
      (continuous_const.mul continuous_id).continuousAt.eventually (ge_mem_nhds
        (show 4*ε*id (0:ℝ) < 1/64 by norm_num))
    filter_upwards [hs,((s.controls hn ht a).and hh).filter_mono nhdsWithin_le_nhds] with u hu hf
    obtain ⟨⟨hx,hy,hc⟩,he⟩ := hf
    exact (clock_lipschitz (Q:=g.scanMatrix (-(w+u • direction a).1)
      (w+u • direction a).2.1 (-N/100)) hc he hu.1 (by positivity : 0 < 16*N)
      hx hy hu.2).trans_eq (by ring)
  intro i j
  refine correct ?_ (hd.matrix_deriv a i j) (hs.mono fun _ h => h.1 i j) h₁
  rw [zero_smul,add_zero,hd.matrix];rfl

end DiagonalSite
end Gauge
end Critical.Shield.Method.Vary
