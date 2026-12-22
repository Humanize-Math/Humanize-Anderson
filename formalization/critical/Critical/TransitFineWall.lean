import Critical.TransitFineAdvance
import Critical.TransitFineRestart
import Critical.TransitHeatUniformWidth

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFineWallInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot
namespace Slice

structure Wall (s : Gauge W φ m B A) (C : ℝ) : Prop where
  size : 0 ≤ C
  high : 4 ≤ A
  leak : Shot.leak ⌊A⌋₊ ≤ 1
  probes : Room.RateProbes s C
  heated : ∀ {w} (h : s.Room w) {i j : ℕ}, i ≤ j → ∀ hj : j < s.grid.k, ∀ z u a,
    Prefilter (stamp_pos s i) C 0 (h.sensorInput hj z ((m.probes (Real.sqrt (s.grid.t (j+1)))).p a u))
  compression : ∀ {w} (h : s.Room w) {j} (hj : j < s.grid.k), ∀ z v D x,
    ‖h.vectorRate j z v D x - h.sensorInserted hj z v D x‖ ≤
      compressionCost C β A (Room.heatReserve m) ‖D‖ v

theorem walls (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    {b : ℝ} (hb : 0 < b) (K : ℝ) (hk : 0 ≤ K)
    (hu : uniformWidth W φ m B hb K ≤ m.C)
    (hl : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) (h : Alarm.Family m) :
    ∃ C : ℝ, ∀ᶠ A in atTop, ∀ (s : Gauge W φ m B A), Wall s C := by
  obtain ⟨_,_,hd⟩ := uniform_window W φ m B hb K hu hl h
  obtain ⟨γ,C,hγ,hC,hp⟩ := pulse_preimages h
  have hD := q.setup.pos
  have hc : max C K ≤ (1+4/(10*q.setup.δ))*max C K :=
    le_mul_of_one_le_left (hC.trans (le_max_left _ _)) (le_add_of_nonneg_right (by positivity))
  refine ⟨(1+4/(10*q.setup.δ))*max C K,?_⟩
  filter_upwards [hd 0 0,meshes hp q.setup,eventually_ge_atTop γ⁻¹,
    eventually_ge_atTop (4:ℝ),late_discount 0] with A he ha ht hA hT s
  obtain ⟨ε,D,κ,l,_,hr⟩ := he s
  have hw {i j : ℕ} (hi : i ≤ j) (hj : j < s.grid.k) (u) (a) :
      Prefilter (stamp_pos s i) (max C K) 0 ((m.probes (Real.sqrt (s.grid.t (j+1)))).p a u) := by
    have hn : A-1 ≤ (⌊A⌋₊:ℝ) := by linarith only [Nat.lt_floor_add_one A]
    have hn' := s.rolling_good.2.1.1
    have ht' : γ⁻¹ ≤ (⌊A⌋₊:ℝ)^2 := by
      exact ht.trans (by nlinarith only [hA,hn])
    have hl' : stamp s i ≤ γ*Real.sqrt (s.grid.t (j+1))^2 := by
      rw [Real.sq_sqrt (s.grid.pos _).le,stamp,div_le_iff₀ (sq_pos_of_pos hn')]
      refine (div_le_self (s.grid.pos _).le (by norm_num : (1:ℝ) ≤ 16)).trans ?_
      rw [mul_right_comm]
      refine (s.grid.increasing (Nat.succ_le_succ hi) hj).trans ?_
      exact le_mul_of_one_le_left (s.grid.pos _).le (by
        rw [mul_comm]
        exact (inv_le_iff_one_le_mul₀ hγ).mp ht')
    exact (ha s.grid j hj _ hl' a u).mono (le_max_left _ _) le_rfl
  refine ⟨(hC.trans (le_max_left _ _)).trans hc,hA,hT.2,?_,?_,?_⟩
  · intro j hj y i
    exact (hw le_rfl hj y i).norm_bound.trans hc
  · intro w g i j hi hj z u a
    exact g.sensor_prefilter hj z ((stamp_le s hA).trans
      (div_le_div_of_nonneg_right (s.grid.increasing (Nat.succ_le_succ hi) hj)
        (by norm_num))) (hw hi hj u a)
  · intro w g j hj z v H x
    refine (hr.comp g hj z v H x).trans ?_
    exact add_le_add le_rfl (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk ((le_max_right C K).trans hc) 2)
        (by positivity)) (sq_nonneg _))

end Slice


end Gauge
end Critical.Shield.Method.Vary
