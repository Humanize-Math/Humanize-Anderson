import Critical.TransitMomentSource
import Critical.AlarmFluxStability

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitMomentRitzInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Shot Shot.Backheat

private theorem slot_ritz (q : Plan β) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
    ∀ {m : Method q.setup} {A : ℝ} {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j < s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j),
      let a := h.contact hj.le hy
      a.S ≤ 1 → 2*Real.pi*Real.sqrt a.S ≤ 1 →
      ∀ (z : ℕ → Ω) (x : UnitTorus) (R : ℝ) (f : UnitTorusL2),
      ‖Decay.weight (screeningDistanceWeight x (Real.sqrt a.S) 1) f‖ ≤ Real.exp 5 →
      Local.Ritz h.symbol (h.layer j z) a.S (C*Real.exp (-d*(R/Real.sqrt a.S)))
        (testing R x) Set.univ f := by
  obtain ⟨α,D,hα,hD,hmat⟩ := Decay.matrix_cost
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  have hD' : 0 ≤ max heatCost D := hD.trans (le_max_right _ _)
  obtain ⟨C,d,hC,hd',hritz⟩ := Decay.ritz_uniform hd hD' zero_lt_one hα (Real.exp 5)
  refine ⟨C,d,hC,hd',?_⟩
  intro m A s w h j hj y hy a hs hπ z x R f hp
  let r := Real.sqrt a.S
  have hr : 0 < r := Real.sqrt_pos.mpr a.positive
  have hu : r ≤ 1 := Real.sqrt_le_one.mpr hs
  have ht : r^2 = a.S := Real.sq_sqrt a.positive.le
  obtain ⟨H,hH,hH'⟩ := (isCompact_univ (X := UnitTorus)).isBounded.subset_closedBall_lt R x
  have htop : testing H x = Set.univ := Set.eq_univ_of_univ_subset hH'
  have hv : Decay.Prepared ((h.stage j).V (restore W z)) r (max heatCost D) :=
    Decay.Prepared.mono (h.face_decay hj z hr ((s.grid.onArc hj.le hy).before.trans_eq ht.symm))
      (le_max_left _ D)
  have ha : Decay.KernelCost h.symbol r α (max heatCost D) := by
    intro ψ κ hψ hκ
    exact (hmat h.cube hr hu hπ hψ hκ).mono
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _))
  have hg : Screen.Lower h.symbol (Screen.form ((h.stage j).A (restore W z))) (r^2)
      (10*q.setup.δ) := by rw [ht]; exact h.arc_gap hj hy z
  have hh := hritz hr hu (h.stage j) (restore W z) h.cube (h.kinetic_stage j)
    hv h.symbol ha hg x f hp R H
  rw [ht,htop,min_eq_left hH.le] at hh
  exact hh

def SlotRitz (s : Gauge W φ m B A) (h : s.Room w) {y : ℝ} (hj : j < s.grid.k)
    (hy : y ∈ s.grid.arc j) (U : ℝ) : Prop :=
  let a := h.contact hj.le hy
  ∀ (z : ℕ → Ω) (x : UnitTorus) (f : UnitTorusL2),
    ‖Decay.weight (screeningDistanceWeight x (Real.sqrt a.S) 1) f‖ ≤ Real.exp 5 →
    Local.Ritz h.symbol (h.layer j z) a.S ((10*q.setup.δ)*U^2)
      (testing (A^2*Real.sqrt a.S) x) Set.univ f

theorem slot_decay (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j < s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j),
      2*Real.pi*Real.sqrt (h.contact hj.le hy).S ≤ 1 →
      ∃ U : ℝ, 0 ≤ U ∧ U ≤ Real.exp (-20*A) ∧ s.SlotRitz h hj hy U := by
  obtain ⟨C,d,hC,hd,hritz⟩ := slot_ritz (W := W) (φ := φ) (B := B) q
  let δ := 10*q.setup.δ
  have hδ : 0 < δ := mul_pos (by norm_num) q.setup.pos
  filter_upwards [eventually_ge_atTop (41/d),eventually_ge_atTop (C/δ)] with A ha ha'
  intro s w h j hj y hy hπ
  have hp := (div_pos hC hδ).trans_le ha'
  let U := Real.sqrt (C*Real.exp (-d*A^2)/δ)
  have he : δ*U^2 = C*Real.exp (-d*A^2) := by
    rw [show U^2 = _ from Real.sq_sqrt (by positivity : 0 ≤ C*Real.exp (-d*A^2)/δ)]
    field_simp
  refine ⟨U,Real.sqrt_nonneg _,?_,?_⟩
  · apply le_of_sq_le_sq _ (Real.exp_pos _).le
    apply le_of_mul_le_mul_left _ hδ
    rw [he, sq (Real.exp _),← Real.exp_add]
    have hl := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp ha) hp.le
    have hc : C ≤ δ * Real.exp A := by
      rw [mul_comm]
      exact (div_le_iff₀ hδ).mp (ha'.trans (by linarith only [Real.add_one_le_exp A]))
    apply le_trans (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le)
    rw [mul_assoc,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hl])) hδ.le
  · intro z x f hf
    let a := h.contact hj.le hy
    change Local.Ritz h.symbol (h.layer j z) a.S (10*q.setup.δ*U^2) _ _ _
    have hv := hritz h hj hy (h.shot_unit hj hy) hπ z x (A^2*Real.sqrt a.S) f hf
    rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr a.positive).ne'] at hv
    rw [show 10*q.setup.δ*U^2 = _ from he]
    exact hv

end Gauge
end Critical.Shield.Method.Vary
