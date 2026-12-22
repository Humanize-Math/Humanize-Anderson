import Critical.TransitHeatFarSupport
import Critical.TransitHeatFarCost

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatFarEdgeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

private theorem distant_scale {S t X L p M Z : ℝ} (hS : S ≤ 2*t) (hU : S ≤ 1)
    (hx : 0 ≤ X) (hl : 0 ≤ L) (hp : 0 ≤ p) (hm : 0 ≤ M) (hz : 0 ≤ Z) :
    4 * (S*(X*(L+p*(M+Z))) + (0:ℝ)) ≤ 8*X*(t*L+p*(M+2*Z)) := by
  have h₁ := mul_le_mul_of_nonneg_right hS (mul_nonneg hx hl)
  have h₂ := mul_le_mul_of_nonneg_right hU (by positivity : 0 ≤ X*p*(M+Z))
  linarith only [h₁,h₂,show 0 ≤ X*p*(M+3*Z) by positivity]

theorem distant_edge {d n : ℕ} {η C' ε' Z : ℝ}
    (hq : ArcWindow s (d+1) (2*n+3) η C' ε')
    (hD : t₀ ≤ A^d*t₁) (ht : A*t₁ ≤ t₀) (x : UnitTorus × UnitTorus)
    (hx : 3*A^2*Real.sqrt (c₀).S < dist x.1 x.2)
    (hv : ∀ c, c = x.1 ∨ c = x.2 → h.Vacant z c (A^2*Real.sqrt t₀) (t₁/8) i (j+1))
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
  have hx' : ∀ c, c = x.1 ∨ c = x.2 → h.Vacant z c r (t₁/8) i (j+1) :=
    fun c hc l hl hl' a ha => hv c hc l hl hl' a (ha.trans (add_le_add hr' le_rfl))
  have h₀ := s.grid.pos (j+1)
  have h₁ := s.grid.pos (i+1)
  have h₂ : 4*t₁ ≤ (c₀).S :=
    ((mul_le_mul_of_nonneg_right (by linarith only [s.large] : 4 ≤ A) h₁.le).trans ht).trans
      (h.shot_before hj hy)
  have h₃ : s.grid.t (j+1+1) ≤ A^(d+1)*t₁ := by
    rw [pow_succ',mul_assoc]
    exact (shot_step hj).trans (mul_le_mul (by linarith only [s.large]) hD h₀.le s.pos.le)
  have ha := (c₀).positive
  have hb : 0 < 24*(A^2*Real.sqrt t₀) := by have := s.pos; positivity
  have hi' := hi.trans (Nat.lt_succ_self _)
  have heq : (c₀).b.ref.D = (d₀).b.ref.D :=
    (h.kinetic_stage _).trans (h.kinetic_stage _).symm
  have h₄ := h.shot_before hj hy
  have h₅ : r+(r+Real.sqrt t₀/5) < dist x.1 x.2 := by
    have hu : Real.sqrt t₀ ≤ Real.sqrt (c₀).S := Real.sqrt_le_sqrt h₄
    have h₆ : 1 ≤ A^2 := one_le_pow₀ (by linarith only [s.large])
    linarith only [hu,hx,hr',Real.sqrt_nonneg t₀,
      mul_le_mul_of_nonneg_right h₆ (Real.sqrt_nonneg t₀),mul_le_mul_of_nonneg_left hu (sq_nonneg A)]
  obtain ⟨hl,hu',hl'⟩ := hq.active h hj hy hi' h₃ h₂ z x.1 (hx' _ (Or.inl rfl))
  obtain ⟨hr,hv',hr'₀⟩ := hq.active h hj hy hi' h₃ h₂ z x.2 (hx' _ (Or.inr rfl))
  obtain ⟨u,h₂,h₃⟩ := h.shot_ritz hj hy z hq.positive hl'
  obtain ⟨u',h₂',h₃'⟩ := h.shot_ritz hj hy z hq.positive hr'₀
  have he := h.away_estimate hj.le hi'.le z v V hc h₅ hu' hv' h₂ h₂' h₃ h₃'
  have hg := mul_le_mul_of_nonneg_left hr' (by norm_num : (0:ℝ) ≤ 24)
  have hu := far_bilinear (c₀) (d₀) z (x := x) heq hb
    (hl.extend (by rw [dist_self,add_zero]; exact hg) le_rfl le_rfl) (hr.extend (by rw [dist_self,add_zero]; exact hg) le_rfl le_rfl) v.2.1 (V (j+1)) (V i) he
  have ho : (d₀).S ≤ (c₀).S :=
    (h.face_time (hi.trans (Nat.lt_of_succ_lt hj))).trans_le (h.shot_order hj hy hi')
  have hf := hu.trans (far_bound (c₀) (d₀) hq.drift (h.shot_unit hj hy) ho hz
    (Real.sqrt_nonneg _) (norm_nonneg _) hh (norm_nonneg _))
  refine hf.trans ?_
  rw [← add_zero ((c₀).S * _)]
  exact distant_scale ((h.shot_after hj hy).trans (shot_step hj)) (h.shot_unit hj hy)
    (pow_nonneg (pow_nonneg s.pos.le _) _) (Real.sqrt_nonneg _) (Real.exp_pos _).le
    (norm_nonneg _) hz
end Room

end Gauge
end Critical.Shield.Method.Vary
