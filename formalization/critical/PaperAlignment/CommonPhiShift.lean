import PaperAlignment.CommonPhiWindow
import Critical.AnnulusHistory

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiShiftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent VaryMatrix
open scoped ContinuousMap
namespace PhiPlane
open Gauge (amplification amplification_nonneg gateRate gateRate_nonneg historyExponent jitterRate
  jitter_nonneg jitter_control)
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j < a.grid.k) (z z' : ℕ → Ω)
local notation "τ" => a.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

def atPoint (j : ℕ) (z : ℕ → Ω) : Sample Unit where
  ref := (h.stage j).ref
  V _ := (h.stage j).V (restore W z)
  meas _ := measurable_const
  symm _ := (h.stage j).symm (restore W z)

include hj in
theorem paired_gate {η : ℝ} (hv : ‖h.phase j (restore W z) - h.phase j (restore W z')‖ ≤ η) :
    Above α₀ (h.layer j (restore W z)) α₀ (h.layer j (restore W z')) τ (17*η*(τ/δ₀)) := by
  have ht := a.grid.pos (j+1)
  have hd := mul_pos (show (0:ℝ) < 10 by norm_num) q.setup.pos
  have he := (norm_nonneg _).trans hv
  obtain ⟨hg,hg'⟩ := h.allowed.phiSymbol hₐ j
  exact Prescribed.compare_scaled (b:=h.atPoint j z) (c:=h.atPoint j z') (z:=())
    ht hd hg hg hg' hg' (h.decision_gap hj (restore W z'))
    (le_refl 0) (by intros; simp) hv (h.allowed.phiBounded hₐ hj.le (restore W z'))
    (by rwa [zero_mul]) (by positivity)

include hj in
theorem paired_mask {η ρ : ℝ} (hv : ‖h.phase j (restore W z) - h.phase j (restore W z')‖ ≤ η)
    (hy : ∀ x, |m.input W a.grid ⌊n⌋₊ j (restore W z) x -
      m.input W a.grid ⌊n⌋₊ j (restore W z') x| ≤ ρ) (x : UnitTorus) :
    |h.mask j (restore W z) x - h.mask j (restore W z') x| ≤ gateRate m switch_exists.choose*τ*η + jitterRate*ρ := by
  let L := switch_exists.choose
  have hl : 0 ≤ L := switch_exists.choose_spec.1.le
  have hs : Switch L := switch_exists.choose_spec.2
  have ht := a.grid.pos (j+1)
  have hd := mul_pos (show (0:ℝ) < 10 by norm_num) q.setup.pos
  have he := (norm_nonneg _).trans hv
  have h₁ := paired_gate h hj z z' hv
  have h₂ := paired_gate h hj z' z (by rwa [norm_sub_rev] : ‖h.phase j (restore W z') -
    h.phase j (restore W z)‖ ≤ η)
  have ht₁ : ∀ x, |(h.node j).F (restore W z) x - (h.node j).F (restore W z') x| ≤
      (L/m.H+L/δ₀)*((17*η*(τ/δ₀))*(2*m.H+1+6*δ₀)) := by
    exact decision_change (d := h.atPoint j z) (e := h.atPoint j z') (z := ())
      ht hd (by positivity : 0 ≤ 17*η*(τ/δ₀)) (h.decision_gap hj (restore W z)) (h.decision_gap hj (restore W z'))
      h₁ h₂ (m.probes _) m.pos hl hs (m.width.B*Real.sqrt τ) (m.C*(⌊n⌋₊:ℝ)*Real.sqrt τ)
  let ξ := m.input W a.grid ⌊n⌋₊ j
  let b := (h.node j).smooth m.d (Real.sqrt_pos.mpr ht)
  let u := restore W z
  let v := restore W z'
  have hu := (h.node j).delta m.d (Real.sqrt_pos.mpr ht) u v x (fun y _ => ht₁ y)
  have hw := (jitter_control.choose_spec.2 (ξ u x) (ξ v x)).trans
    (mul_le_mul_of_nonneg_left (hy x) jitter_control.choose_spec.1)
  change |ψ (b u x + j₀ (ξ u x)) - ψ (b v x + j₀ (ξ v x))| ≤ _
  rw [ψ,ψ]
  refine (hs _ _).trans ?_
  rw [sub_sub_sub_cancel_right,← mul_sub,add_sub_add_comm,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add hu hw)) (by norm_num : (0:ℝ) ≤ 2)) hl).trans_eq ?_
  unfold gateRate jitterRate
  dsimp only [L]
  ring

include hj in
theorem paired_update {η ρ : ℝ} (hρ : 0 ≤ ρ)
    (hv : ‖h.phase j (restore W z) - h.phase j (restore W z')‖ ≤ η)
    (hy : ∀ x, |m.input W a.grid ⌊n⌋₊ j (restore W z) x -
      m.input W a.grid ⌊n⌋₊ j (restore W z') x| ≤ τ*ρ) :
    ‖phiInsert a hₐ j (h.mask j (restore W z)) - phiInsert a hₐ j (h.mask j (restore W z'))‖ ≤
      amplification m * η + q.setup.M*jitterRate*ρ := by
  let L := switch_exists.choose
  have hh := switch_exists.choose_spec
  have hl : 0 ≤ L := hh.1.le
  let T := Phi.operator hₐ (a.grid.pos (j+1)) a.rolling_good.2.1.1
  have he := (norm_nonneg _).trans hv
  have ht := a.grid.pos (j+1)
  have hM := q.setup.nonneg
  have hf : ‖T‖ ≤ 1 := Phi.contract hₐ ht a.rolling_good.2.1.1
  have h₁ := multiplication_variation (h.mask j (restore W z)) (h.mask j (restore W z'))
    (add_nonneg (mul_nonneg (mul_nonneg (gateRate_nonneg m hl) ht.le) he)
      (mul_nonneg jitter_nonneg (mul_nonneg ht.le hρ)))
    (paired_mask h hj z z' hv hy)
  refine (correction_variation q.setup.M τ T (Screen.multiplication (h.mask j (restore W z)))
    (Screen.multiplication (h.mask j (restore W z')))).trans
      ((mul_le_mul ?_ h₁ (norm_nonneg _) (by positivity : 0 ≤ q.setup.M/τ)).trans_eq ?_)
  · rw [ContinuousLinearMap.adjoint.norm_map,abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) hf).trans
      (mul_le_of_le_one_right (by positivity) hf)
  · unfold amplification
    field_simp
    ring


theorem paired_history (hj : j ≤ a.grid.k) {η ρ : ℝ} (hρ : 0 ≤ ρ)
    (hv : ‖h.allowed.base.V (restore W z) - h.allowed.base.V (restore W z')‖ ≤ η)
    (hy : ∀ i < j, ∀ x, |m.input W a.grid ⌊n⌋₊ i (restore W z) x -
      m.input W a.grid ⌊n⌋₊ i (restore W z') x| ≤ a.grid.t (i+1)*ρ) :
    ‖h.phase j (restore W z) - h.phase j (restore W z')‖ ≤
      (1+amplification m)^j * (η + j*(q.setup.M*jitterRate*ρ)) := by
  have hA := amplification_nonneg m
  have hh := mul_nonneg (mul_nonneg q.setup.nonneg jitter_nonneg) hρ
  induction j with
  | zero =>
    rw [pow_zero,one_mul,Nat.cast_zero,zero_mul,add_zero]
    exact hv
  | succ k ih =>
    have h₁ := ih (Nat.le_of_succ_le hj) (fun i hi => hy i (Nat.lt_succ_of_lt hi))
    have ht := paired_update h hj z z' hρ h₁ (hy k (Nat.lt_succ_self _))
    rw [h.evolve,h.evolve,add_sub_add_comm,Nat.cast_succ]
    refine (norm_add_le _ _).trans ((add_le_add h₁ ht).trans ?_)
    have hx : 1 ≤ (1+amplification m)^(k+1) := one_le_pow₀ (le_add_of_nonneg_right hA)
    have he := le_mul_of_one_le_left hh hx
    rw [pow_succ'] at he ⊢
    linarith only [he]

theorem paired_exp (hj : j ≤ a.grid.k) {η ρ : ℝ} (hρ : 0 ≤ ρ)
    (hv : ‖h.allowed.base.V (restore W z) - h.allowed.base.V (restore W z')‖ ≤ η)
    (hy : ∀ i < j, ∀ x, |m.input W a.grid ⌊n⌋₊ i (restore W z) x -
      m.input W a.grid ⌊n⌋₊ i (restore W z') x| ≤ a.grid.t (i+1)*ρ) :
    ‖h.phase j (restore W z) - h.phase j (restore W z')‖ ≤
      Real.exp (historyExponent m*n) * (η + j*(q.setup.M*jitterRate*ρ)) := by
  refine (paired_history h z z' hj hρ hv hy).trans
    (mul_le_mul_of_nonneg_right ?_ (add_nonneg ((norm_nonneg _).trans hv)
      (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg q.setup.nonneg jitter_nonneg) hρ))))
  have hA := amplification_nonneg m
  have he : 1+amplification m ≤ Real.exp (amplification m) := by
    rw [add_comm]; exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ (by positivity) he _).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp,historyExponent,mul_assoc,mul_comm (j:ℝ)]
  exact mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr hj).trans a.grid.count) hA

#print axioms paired_exp
end PhiPlane
end Critical.Shield.Prescribed
