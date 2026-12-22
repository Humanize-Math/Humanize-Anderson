import Critical.AlarmMountBody
import Critical.RollingGate

/-! On a fixed length the entire last face also participates in
the compact family of barrier tests. This retains both readings
when a terminal insertion interval has length zero. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance alarmAlignTubeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}

theorem through_all (x : State) (y R : ℝ) :
    Through (s.rolling N x) P y R ↔ Through (s.sample x) P y R := by
  let a := s.rolling N x
  let b := s.sample x
  have hs : Sync a b := s.rolling_sync s x le_rfl rfl
  have hp (i : ℕ) : a.pre i = b.pre i :=
    hs.phase i (fun l _ => (congrFun (s.mesh_eq x).2 l).symm)
  have he (i : ℕ) (u : ℝ) : heightAt a P i u = heightAt b P i u := by
    unfold heightAt courseField
    rw [hs.symbol,hp]
  have hk : a.r.k = b.r.k := (s.mesh_eq x).1.symm
  have ht (i : ℕ) : a.r.arc i = b.r.arc i := by
    have hh : a.r.t = b.r.t := (s.mesh_eq x).2.symm
    simp only [Mesh.arc,Mesh.logPoint,hk,hh]
  change Through a P y R ↔ Through b P y R
  simp only [Through,hk,ht,he,hs.input]

theorem fixed_barrier {f : ℝ → State} {R y : ℝ}
    (hR : 0 < R) (hf : ContinuousOn f (Icc 0 1))
    (hs : ∀ t ∈ Icc (0:ℝ) 1, Trajectory.Body.Safe β J N (f t))
    (h₀ : Through (s.sample (f 0)) P y R)
    (h : ∀ t ∈ Icc (0:ℝ) 1, (∀ a ∈ Icc 0 t, Through (s.sample (f a)) P y R) →
      Margin (s.sample (f t)) P y R) :
    ∀ t ∈ Icc (0:ℝ) 1, Through (s.sample (f t)) P y R := by
  obtain ⟨Y,_,_,F,hF,hc⟩ := s.cover (M := fun _ => N) (y := y) continuousOn_const hf
    (fun _ _ => le_rfl) (fun _ _ => (Nat.lt_floor_add_one N).le) hs hR
  have hh (t) (ht : t ∈ Icc (0:ℝ) 1) :
      Through (s.sample (f t)) P y R ↔ ∀ z, F (t,z) ≤ 0 :=
    (s.through_all _ _ _).symm.trans (hc t ht).1
  have hu := Trajectory.no_exit_before zero_le_one F hF
    ((hh 0 (left_mem_Icc.mpr zero_le_one)).mp h₀)
  have hv : ∀ t ∈ Icc (0:ℝ) 1, ∀ z, F (t,z) < 0 := by
    apply hu
    intro t ht hj
    apply (hc t ht).2
    rw [s.through_all]
    have he := h t ht fun a ha => (hh _ ⟨ha.1,ha.2.trans ht.2⟩).mpr (hj a ha)
    intro i hi u hu hv
    exact (he _ hi _ hu hv).trans (mul_le_mul_of_nonneg_right
      (by linarith only [hR]) (s.sample (f t)).i.variance_pos.le)
  exact fun t ht => (hh t ht).mpr (fun z => (hv t ht z).le)

end Gauge
end Critical.Shield.Method.Vary
