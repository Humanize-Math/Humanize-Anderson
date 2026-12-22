import Critical.ClockDiagonalStrip

/-! The physical clock has a local Lipschitz bound in the interior, and continuity at the endpoints. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance diagonalLocalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



namespace LocalModes
variable (h : g.LocalModes N w)
include h

theorem entry (i j : Fin 4) : NearLip (g.movingEntry N i j) w := by
  obtain ⟨K,hK,U,hU,h⟩ := h
  exact ⟨K,hK,U,hU,fun u hu v hv => (Real.dist_eq ..).trans_le ((h u hu v hv).2 i j)⟩

theorem variance : NearLip (fun u : Input => g.scanVar (-u.1) u.2.1 (-N/100)) w := by
  obtain ⟨K,hK,U,hU,h⟩ := h
  exact ⟨K,hK,U,hU,fun u hu v hv => (Real.dist_eq ..).trans_le (h u hu v hv).1⟩

theorem clock_cont (hp : 0 < g.scanVar (-w.1) w.2.1 (-N/100)) :
    ContinuousAt (g.movingClock N) w := by
  let Q (u : Input) := g.scanMatrix (-u.1) u.2.1 (-N/100)
  have hc : ContinuousAt Q w := tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
    (h.entry i j).continuousAt
  have hd : Continuous (fun H : KineticMatrix => H.det) := continuous_id.matrix_det
  exact ((hd.continuousAt.comp hc).sqrt).div
    (continuousAt_const.mul h.variance.continuousAt) (mul_ne_zero d₀_range.1.ne' hp.ne')

theorem clock (hp : 0 < g.scanVar (-w.1) w.2.1 (-N/100))
    (hG : matrixCube (g.scanMatrix (-w.1) w.2.1 (-N/100)) (1/64)) :
    NearLip (g.movingClock N) w := by
  let Q (u : Input) := g.scanMatrix (-u.1) u.2.1 (-N/100)
  let V (u : Input) := g.scanVar (-u.1) u.2.1 (-N/100)
  let H := 2/V w
  have hw : 0 < V w := hp
  have hH : 0 < H := by unfold H;positivity
  have he : 1/H < V w := by
    unfold H
    field_simp
    linarith
  have hn : ∀ᶠ u in 𝓝 w, 1/H ≤ V u := h.variance.continuousAt.eventually (le_mem_nhds he)
  obtain ⟨K,hK,U,hU,h⟩ := h
  let S := {u | u ∈ U ∧ 1/H ≤ V u ∧ K*dist u w ≤ 1/128}
  have hs : S ∈ 𝓝 w := by
    have hc : Continuous (fun u : Input => K*dist u w) := by fun_prop
    have hh : K * dist w w < 1/128 := by rw [dist_self,mul_zero];norm_num
    filter_upwards [hU,hn,(hc.tendsto w).eventually (ge_mem_nhds hh)]
      with u hu hv hd using ⟨hu,hv,hd⟩
  have hd := d₀_range.1
  refine ⟨(36*K*H+2*K*H^2)/d₀,by positivity,S,hs,?_⟩
  rintro u ⟨hu,h₁,h₃⟩ v ⟨hv,h₂,h₄⟩
  have hc : matrixCube (Q v) (1/32) := by
    intro i j
    exact (abs_sub_le _ (Q w i j) _).trans ((add_le_add
      (((h v hv w (mem_of_mem_nhds hU)).2 i j).trans h₄) (hG i j)).trans (by norm_num))
  have hs' : K*dist u v ≤ 1/64 := by
    have he := mul_le_mul_of_nonneg_left (dist_triangle u w v) hK.le
    rw [dist_comm w v,mul_add] at he
    linarith only [he,h₃,h₄]
  rw [Real.dist_eq]
  exact (clock_lipschitz (Q:=Q u) hc hs' (h u hu v hv).2 hH h₁ h₂ (h u hu v hv).1).trans_eq
    (by ring)
end LocalModes

end Gauge
end Critical.Shield.Method.Vary
