import PaperAlignment.PowerMicroObservation
import Critical.SpatialTotalScarcity

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Room
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
open MeanPath
variable {L R A M t ρ : ℝ} {w : Input} {s : Gauge W φ m B A} {j k : ℕ}
open Shot Alarm.OffBall Board.Micro


open Spatial
open scoped Classical
variable {τ : ℝ} {a : Setup β}

def band (r : Mesh a N τ) (u : ℝ) :=
  (Finset.range r.k).filter (fun j => u ≤ r.t (j+1) ∧ r.t (j+1) ≤ 12*u)

theorem at_power (r : Mesh a N τ) (hj : j < r.k) :
    (1+a.g)^j*τ = r.t j := by
  induction j with
  | zero => rw [pow_zero,one_mul]; exact r.start.symm
  | succ j ih =>
    rw [pow_succ',mul_assoc,ih (Nat.lt_of_succ_lt hj)]
    exact r.full j hj

theorem band_count (r : Mesh a N τ) {K : ℕ} (hK : 24 < (1+a.g)^K) (u : ℝ) :
    (band r u).card ≤ K := by
  by_cases hn : (band r u).Nonempty
  · let i := (band r u).min' hn
    obtain ⟨hi,h₁,_⟩ := Finset.mem_filter.mp ((band r u).min'_mem hn)
    have hi' : i < r.k := Finset.mem_range.mp hi
    have hu : u ≤ 2*r.t i := h₁.trans ((r.step i hi').2.trans
      (mul_le_mul_of_nonneg_right (by linarith only [a.step,a.small]) (r.pos i).le))
    have hh : band r u ⊆ Finset.Ico i (i+K) := by
      intro j hj
      obtain ⟨hj',_,h₃⟩ := Finset.mem_filter.mp hj
      have hk : j < r.k := Finset.mem_range.mp hj'
      refine Finset.mem_Ico.mpr ⟨Finset.min'_le _ j hj,?_⟩
      by_contra! hle
      have hh : (1+a.g)^K*r.t i = r.t (i+K) := by
        rw [← at_power r (hle.trans_lt hk),← at_power r hi',← mul_assoc,← pow_add,add_comm K i]
      have hlt : 24*r.t i < r.t (i+K) := (mul_lt_mul_of_pos_right hK (r.pos i)).trans_eq hh
      have hm := (r.increasing hle hk.le).trans (r.step j hk).1
      linarith only [hu,hlt,hm,h₃]
    exact (Finset.card_le_card hh).trans (by rw [Nat.card_Ico]; omega)
  rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.card_empty]
  exact Nat.zero_le _

theorem first_quarter (T : ℝ) (hu : 0 < t) (ht : t ≤ Real.exp (2*T)) :
    ∃ i : ℕ, stepRadius T i ^ 2 ≤ t ∧ t ≤ 4*stepRadius T i ^ 2 := by
  have hex : ∃ i : ℕ, stepRadius T i ^ 2 ≤ t := by
    obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (3*Real.exp (2*T)/t) (by norm_num : (1:ℝ) < 4)
    refine ⟨i,?_⟩
    rw [step_sq,quarterTime,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm t]
    exact (div_lt_iff₀ hu).mp hi |>.le.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (Nat.le_succ i)) hu.le)
  refine ⟨Nat.find hex,Nat.find_spec hex,?_⟩
  generalize he : Nat.find hex = i
  cases i with
  | zero =>
    rw [step_sq,quarterTime]
    linarith only [ht,Real.exp_pos (2*T)]
  | succ i =>
    have hv := not_le.mp (Nat.find_min hex (m:=i) (by omega))
    rw [step_sq,quarterTime] at hv ⊢
    rw [pow_succ (4:ℝ) (i+1)]
    exact hv.le.trans_eq (by ring)
end Critical.Shield.Method.Vary.Gauge.Room
end
