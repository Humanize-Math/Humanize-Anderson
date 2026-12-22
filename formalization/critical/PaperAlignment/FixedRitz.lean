import PaperAlignment.FixedStage
import Critical.TransitArcIsoRitz

/-! The comparison by local minimizers is uniform in the chosen measurement. -/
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


variable {g : Gauge W φ m B A} {w u : Input} {x₀ : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))



open Shot Shot.Backheat

private theorem ref_ritz (q : Plan β) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
    ∀ {m : Method q.setup} {A : ℝ} {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {y : ℝ} (p : s.Shot y) (hj : s.grid.firstFace y < s.grid.k)
      {x₀ : State} (hx₀ : Allows β w x₀),
      let a := h.contact p.bound p.arc
      a.S ≤ 1 → 2*Real.pi*Real.sqrt a.S ≤ 1 →
      ∀ (z : ℕ → Ω) (x : UnitTorus) (R : ℝ) (f : UnitTorusL2),
      ‖Decay.weight (screeningDistanceWeight x (Real.sqrt a.S) 1) f‖ ≤ Real.exp 5 →
      Local.Ritz (matrixHeat (G x₀) (cube x₀ hx₀.1)) (h.layer (s.grid.firstFace y) z) a.S (C*Real.exp (-d*(R/Real.sqrt a.S)))
        (testing R x) Set.univ f := by
  obtain ⟨α,D,hα,hD,hmat⟩ := Decay.matrix_cost
  have hd : 0 < (β/2) := half_pos q.beta
  have hD' : 0 ≤ max heatCost D := hD.trans (le_max_right _ _)
  obtain ⟨C,d,hC,hd',hritz⟩ := Decay.ritz_uniform hd hD' zero_lt_one hα (Real.exp 5)
  refine ⟨C,d,hC,hd',?_⟩
  intro m A s w h y p hj x₀ hx₀ a hs hπ z x R f hp
  let j := s.grid.firstFace y
  let b := matrixHeat (G x₀) (cube x₀ hx₀.1)
  let r := Real.sqrt a.S
  have hr : 0 < r := Real.sqrt_pos.mpr a.positive
  have hu : r ≤ 1 := Real.sqrt_le_one.mpr hs
  have ht : r^2 = a.S := Real.sq_sqrt a.positive.le
  obtain ⟨H,hH,hH'⟩ := (isCompact_univ (X := UnitTorus)).isBounded.subset_closedBall_lt R x
  have htop : testing H x = Set.univ := Set.eq_univ_of_univ_subset hH'
  have hv : Decay.Prepared ((h.stage j).V (restore W z)) r (max heatCost D) :=
    Decay.Prepared.mono (h.face_decay hj z hr ((s.grid.onArc hj.le p.arc).before.trans_eq ht.symm))
      (le_max_left _ D)
  have ha : Decay.KernelCost b r α (max heatCost D) := by
    intro ψ κ hψ hκ
    exact (hmat (cube x₀ hx₀.1) hr hu hπ hψ hκ).mono
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _))
  have hg : Screen.Lower b (Screen.form ((h.stage j).A (restore W z))) (r^2)
      ((β/2)) := by rw [ht]; exact p.ref_stage_gap h hx₀ z
  have hh := hritz hr hu (h.stage j) (restore W z) h.cube (h.kinetic_stage j)
    hv b ha hg x f hp R H
  rw [ht,htop,min_eq_left hH.le] at hh
  exact hh

def RefRitz (s : Gauge W φ m B A) (h : s.Room w) {y : ℝ} (p : s.Shot y)
    {x₀ : State} (hx₀ : Allows β w x₀) (U : ℝ) : Prop :=
  let a := h.contact p.bound p.arc
  ∀ (z : ℕ → Ω) (x : UnitTorus) (f : UnitTorusL2),
    ‖Decay.weight (screeningDistanceWeight x (Real.sqrt a.S) 1) f‖ ≤ Real.exp 5 →
    Local.Ritz (matrixHeat (G x₀) (cube x₀ hx₀.1)) (h.layer (s.grid.firstFace y) z) a.S (((β/2))*U^2)
      (testing (A^2*Real.sqrt a.S) x) Set.univ f


theorem ref_decay (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {y : ℝ} (p : s.Shot y) (_hj : s.grid.firstFace y < s.grid.k)
      {x₀ : State} (hx₀ : Allows β w x₀),
      2*Real.pi*Real.sqrt (h.contact p.bound p.arc).S ≤ 1 →
      ∃ U : ℝ, 0 ≤ U ∧ U ≤ Real.exp (-20*A) ∧ s.RefRitz h p hx₀ U := by
  obtain ⟨C,d,hC,hd,hritz⟩ := ref_ritz (W := W) (φ := φ) (B := B) q
  let δ := (β/2)
  have hδ : 0 < δ := half_pos q.beta
  filter_upwards [eventually_ge_atTop (41/d),eventually_ge_atTop (C/δ)] with A ha ha'
  intro s w h y p hj x₀ hx₀ hπ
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
    let a := h.contact p.bound p.arc
    change Local.Ritz (matrixHeat (G x₀) (cube x₀ hx₀.1)) (h.layer (s.grid.firstFace y) z) a.S ((β/2)*U^2) _ _ _
    have hv := hritz h p hj hx₀ (h.shot_unit hj p.arc) hπ z x (A^2*Real.sqrt a.S) f hf
    rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr a.positive).ne'] at hv
    rw [show (β/2)*U^2 = _ from he]
    exact hv

end Gauge
end Critical.Shield.Method.Vary
