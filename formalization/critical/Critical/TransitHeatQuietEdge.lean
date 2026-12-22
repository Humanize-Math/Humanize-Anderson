import Critical.TransitHeatQuiet

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatQuietEdgeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Room

variable (h : s.Room w) {i : ℕ} {y : ℝ} (hj : j+1 < s.grid.k) (hy : y ∈ s.grid.arc (j+1))
    (hi : i < j) (z : ℕ → Ω) (v : Input) (V : ℕ → UnitTorusOperator)
local notation "c₀" => h.contact hj.le hy
local notation "d₀" => h.faceContact (hi.trans (Nat.lt_of_succ_lt hj))
local notation "t₀" => s.grid.t (j+1)
local notation "t₁" => s.grid.t (i+1)
local notation "w₁₆" => Shot.warm_pos (s.grid.pos (i+1))


private theorem quiet_scale {S t X L p M Z : ℝ} (hS : S ≤ 2*t) (hU : S ≤ 1)
    (hx : 0 ≤ X) (hl : 0 ≤ L) (hp : 0 ≤ p) (hm : 0 ≤ M) (hz : 0 ≤ Z) :
    4 * (S*(X*(L+p*(M+Z))) + (0:ℝ)) ≤ 8*X*(t*L+p*(M+2*Z)) := by
  have h₁ := mul_le_mul_of_nonneg_right hS (mul_nonneg hx hl)
  have h₂ := mul_le_mul_of_nonneg_right hU (by positivity : 0 ≤ X*p*(M+Z))
  linarith only [h₁,h₂,show 0 ≤ X*p*(M+3*Z) by positivity]

theorem quiet_edge {d n : ℕ} {η C' ε' Z : ℝ}
    (hq : ArcWindow s (d+1) (2*n+3) η C' ε')
    (hD : t₀ ≤ A^d*t₁) (ht : A*t₁ ≤ t₀) (x : UnitTorus × UnitTorus)
    (hv : ∀ c, c = x.1 ∨ c = x.2 → h.Quiet (j+1) d c z)
    (hc : h.Follows z v V i (j+1)) (hZ : ∀ l ∈ Finset.Icc i (j+1), ‖V l‖ ≤ Z) :
    let T := sandwich (d₀) z v.2.1 (V i)
    let L := Real.sqrt (localEnergy (w₁₆) (T*Backheat.leg (x.2-x.1)) x.1 (24*(A^2*Real.sqrt t₀)))
    Backheat.reading (c₀) (sandwich (c₀) z v.2.1 (V (j+1))) x ≤
      8*(A^(d+1+2))^7*(t₀*L+Real.exp (-η*A)*(‖T‖+2*Z)) := by
  intro T L
  have hc' := hZ i (Finset.mem_Icc.mpr ⟨le_rfl,hi.le.trans (Nat.le_succ _)⟩)
  have hz : 0 ≤ Z := (norm_nonneg _).trans hc'
  have hu := hZ (j+1) (Finset.mem_Icc.mpr ⟨hi.le.trans (Nat.le_succ _),le_rfl⟩)
  have hh : ‖V (j+1)-V i‖ ≤ 2*Z :=
    (norm_sub_le _ _).trans ((add_le_add hu hc').trans_eq (two_mul _).symm)
  let r := aperture A (2*n+3)*Real.sqrt (c₀).S
  have hr : r ≤ aperture A (n+1)*Real.sqrt t₀ := aperture_half n (h.shot_radius hj hy)
  have hr' := hr.trans (mul_le_mul_of_nonneg_right (aperture_le A (n+1)) (Real.sqrt_nonneg _))
  have quiet (c) (hc : c = x.1 ∨ c = x.2) (l) (hl : l ∈ Finset.Ico i (j+1))
      (u : UnitTorus) (hu : dist u c ≤ r+Real.sqrt (s.grid.t (l+1))/10) : h.mask l z u = 0 := by
    obtain ⟨hl,hl'⟩ := Finset.mem_Ico.mp hl
    have hu' := s.grid.increasing (Nat.succ_le_succ hl) (show l+1 ≤ s.grid.k by omega)
    exact hv c hc l hl' (hD.trans (mul_le_mul_of_nonneg_left hu'
      (pow_nonneg s.pos.le _))) u (hu.trans (add_le_add hr' le_rfl))
  have hm' : h.ActiveMajor z v V x.2 r i (j+1) (fun _ => responseGain m*0) := by
    intro l hl
    refine ⟨by simp,fun u hu hu' => ?_⟩
    exact (hu' (quiet x.2 (Or.inr rfl) l hl u hu)).elim
  have hx : ∀ c, c = x.1 ∨ c = x.2 → h.Vacant z c r (t₁/8) i (j+1) :=
    fun c hc l hl _ => quiet c hc l hl
  have h₀ := s.grid.pos (j+1)
  have h₁ := s.grid.pos (i+1)
  have h₂ : 4*t₁ ≤ (c₀).S :=
    ((mul_le_mul_of_nonneg_right (by linarith only [s.large] : 4 ≤ A) h₁.le).trans ht).trans
      (h.shot_before hj hy)
  have h₃ : s.grid.t (j+1+1) ≤ A^(d+1)*t₁ := by
    rw [pow_succ',mul_assoc]
    exact (shot_step hj).trans (mul_le_mul (by linarith only [s.large]) hD h₀.le s.pos.le)
  have h₄ := h.bilinear_bound hj hy (hi.trans (Nat.lt_succ_self _)) z v V hq (by norm_num : (0:ℝ) ≤ 0) hz h₃ h₂
    hh x (mul_le_mul_of_nonneg_left hr' (by norm_num : (0:ℝ) ≤ 24)) hx hm' hc
  dsimp only at h₄
  rw [mul_zero] at h₄
  exact h₄.trans (quiet_scale ((h.shot_after hj hy).trans (shot_step hj)) (h.shot_unit hj hy)
    (pow_nonneg (pow_nonneg s.pos.le _) _) (Real.sqrt_nonneg _) (Real.exp_pos _).le
    (norm_nonneg _) hz)
end Room

end Gauge
end Critical.Shield.Method.Vary
