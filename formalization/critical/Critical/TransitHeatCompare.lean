import Critical.TransitHeatSeal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatCompareInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable (h : s.Room w) {i : ℕ} {y : ℝ} (hj : j < s.grid.k) (hy : y ∈ s.grid.arc j)
    (hi : i < j) (z : ℕ → Ω)
local notation "c₀" => h.contact hj.le hy
local notation "d₀" => h.faceContact (hi.trans hj)
local notation "t₀" => Contact.S (h.contact hj.le hy)
local notation "t₁" => s.grid.t (i+1)
local notation "γ" => 10*q.setup.δ
local notation "w₈" => Shot.Backheat.double_pos (s.grid.pos (i+1))
local notation "w₁₆" => Shot.warm_pos (s.grid.pos (i+1))


variable {X η C ε : ℝ} {d : ℕ}

private theorem edge_mono {a t u p C δ ε σ L : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hu : 0 < u) (hp : 0 ≤ p) (hC : 0 ≤ C) (hδ : 0 < δ) (hL : 0 ≤ L)
    (he : a ≤ t) :
    C + (p*(a/δ*C) + (2/a+2/u)*(a/δ*C)) ≤
      C + (p*(t/δ*C) + (2/t+2/u)*(t/δ*C)) ∧
    p*(L*(a/δ*C)+a*Real.sqrt (ε/σ)) ≤ p*(L*(t/δ*C)+t*Real.sqrt (ε/σ)) := by
  constructor
  · have h₁ : 2/a*(a/δ*C) = 2/δ*C := by field_simp; ring
    have h₂ : 2/t*(t/δ*C) = 2/δ*C := by field_simp; ring
    rw [add_mul (2/a),add_mul (2/t),h₁,h₂]
    gcongr
  · gcongr

include hi in
theorem edge_amount (e : Envelope m A d K η C ε X) (ht : s.grid.t (j+1) ≤ A^d*t₁) :
    h.edgePrice (i := i) hj hy C ≤ X^3 ∧ h.edgeWarm (i := i) hj hy C ε ≤ X^3*Real.exp (-η*A) := by
  obtain ⟨h₁,h₂⟩ := h.heat_amount hj (hi.trans hj) e hi.le ht
  dsimp only [compactPrice,warmLoss,columnSize] at h₁ h₂
  rw [h.face_time hj,h.face_time (hi.trans hj)] at h₁
  rw [h.face_time hj] at h₂
  have hh := edge_mono (ε := ε) (σ := γ) (c₀).positive (s.grid.pos _) (s.grid.pos (i+1))
    (price_nonneg s i j) e.preimage q.beta (show 0 ≤ leak ⌊A⌋₊ by unfold leak; positivity)
    (h.shot_after hj hy)
  exact ⟨hh.1.trans h₁,hh.2.trans h₂⟩

theorem edge_size (e : Envelope m A d K η C ε X) (ht : s.grid.t (j+1) ≤ A^d*t₁) :
    ‖increment (c₀) (d₀) z‖ * t₀ ≤ 4*X := by
  let a := h.faceContact hj
  have ha (r : Contact (ℕ → Ω) β) : ‖r.a.L r.s‖ * r.S ≤ 1 := by
    have hh : ‖r.a.L r.s‖ ≤ r.S⁻¹ := by
      unfold RealAxis.HeatSymbol.L
      exact torusFourierMultiplier_norm_le _ _ _
    exact (mul_le_mul_of_nonneg_right hh r.positive.le).trans_eq (inv_mul_cancel₀ r.positive.ne')
  have hk : t₀ ≤ a.S := (h.shot_after hj hy).trans_eq (h.face_time hj).symm
  have hh := (mul_le_mul_of_nonneg_left hk (norm_nonneg _)).trans (ha a)
  have he : increment (c₀) (d₀) z =
      increment a (d₀) z + ((c₀).a.L (c₀).s - a.a.L a.s) := by
    have hu : (c₀).b.V z = a.b.V z := rfl
    rw [increment,increment,hu]
    abel
  have hv := (mul_le_mul_of_nonneg_left (h.shot_after hj hy) (norm_nonneg _)).trans
    (h.patch_size hj (hi.trans hj) z e hi.le ht)
  rw [he]
  refine (mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans
    (add_le_add le_rfl (norm_sub_le _ _))) (c₀).positive.le).trans ?_
  linarith only [hh,hv,ha (c₀),e.large]

end Room

end Gauge
end Critical.Shield.Method.Vary
