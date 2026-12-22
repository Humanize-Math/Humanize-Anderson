import Critical.OriginMaskDecay
import Critical.DecayMatrixCost
import Critical.DecayRitzUniform
import Critical.LocalUpperDistance

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitEndDecayInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- The constants use only the probe localization and gap constants.
They are independent of the radius of the actual compression. -/
theorem room_ritz_uniform (q : Plan β) {b : ℝ} (hb : 0 < b) (K : ℝ) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
    ∀ {m : Method q.setup} {A : ℝ} {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ}, j < s.grid.k → let t := s.grid.t (j+1)
      let r := Real.sqrt t
      2*Real.pi*r ≤ 1 → m.Localized r b K →
      ∀ (z : ℕ → Ω) (x : UnitTorus) (i : Fin (m.probes r).m), let p := (m.probes r).p i x
      ‖p‖ ≤ K ∧ ∀ R : ℝ, Local.Ritz h.symbol (h.layer j z) t (C*Real.exp (-d*(R/r)))
        (testing R x) Set.univ p := by
  obtain ⟨α,D,hα,hD,hmat⟩ := Decay.matrix_cost
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  have hD' : 0 ≤ max heatCost D := hD.trans (le_max_right _ _)
  obtain ⟨C,d,hC,hd',hritz⟩ := Decay.ritz_uniform hd hD' hb hα K
  refine ⟨C,d,hC,hd',?_⟩
  intro m A s w h j hj t r hπ hloc z x i p
  have hr : 0 < r := Real.sqrt_pos.mpr (s.grid.pos _)
  have hu : r ≤ 1 := Real.sqrt_le_one.mpr (s.grid.unit _ hj)
  have ht : r^2 = t := Real.sq_sqrt (s.grid.pos _).le
  have hp := hloc x i
  refine ⟨(weight_lower hr hu hb x p).trans hp,?_⟩
  intro R
  obtain ⟨H,hH,hH'⟩ := (isCompact_univ (X := UnitTorus)).isBounded.subset_closedBall_lt R x
  have htop : testing H x = Set.univ := Set.eq_univ_of_univ_subset hH'
  have hv : Decay.Prepared ((h.stage j).V (restore W z)) r (max heatCost D) :=
    Decay.Prepared.mono (h.face_decay hj z hr ((s.grid.step j hj).1.trans_eq ht.symm))
      (le_max_left _ D)
  have ha : Decay.KernelCost h.symbol r α (max heatCost D) := by
    intro ψ κ hψ hκ
    exact (hmat h.cube hr hu hπ hψ hκ).mono
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _))
  have hg : Screen.Lower h.symbol (Screen.form ((h.stage j).A (restore W z))) (r^2)
      (10*q.setup.δ) := by rw [ht]; exact h.gap hj z
  have hh := hritz hr hu (h.stage j) (restore W z) h.cube (h.kinetic_stage j)
    hv h.symbol ha hg x p hp R H
  rw [ht,htop,min_eq_left hH.le] at hh
  exact hh

theorem room_ritz (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hm : m.Profiles) (B : ℝ) :
    ∃ K C d : ℝ, 0 ≤ K ∧ 0 < C ∧ 0 < d ∧ ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w) {j : ℕ}, j < s.grid.k →
      let t := s.grid.t (j+1)
      let r := Real.sqrt t
      ∀ (z : ℕ → Ω) (x : UnitTorus) (i : Fin (m.probes r).m), let p := (m.probes r).p i x
      ‖p‖ ≤ K ∧ ∀ R : ℝ, Local.Ritz h.symbol (h.layer j z) t (C*Real.exp (-d*(R/r)))
        (testing R x) Set.univ p := by
  obtain ⟨b,K,hb,hp⟩ := hm
  obtain ⟨C,d,hC,hd,hh⟩ := room_ritz_uniform (W := W) (φ := φ) (B := B) q hb K
  refine ⟨|K|,C,d,abs_nonneg _,hC,hd,?_⟩
  have hπ : ∀ᶠ r in 𝓝[>] (0:ℝ), 2*Real.pi*r ≤ 1 :=
    (show ∀ᶠ r in 𝓝 (0:ℝ), 2*Real.pi*r ≤ 1 from
      (continuous_const.mul continuous_id).continuousAt.eventually
        (ge_mem_nhds (show (2*Real.pi)*(0:ℝ) < 1 by norm_num))).filter_mono nhdsWithin_le_nhds
  filter_upwards [meshes (hπ.and hp) q.setup] with A hA s w h j hj t r z x i p
  obtain ⟨h₁,h₂⟩ := hA s.grid j hj
  obtain ⟨h₃,h₄⟩ := hh h hj h₁ h₂ z x i
  exact ⟨h₃.trans (le_abs_self _),h₄⟩

end Gauge
end Critical.Shield.Method.Vary
