import Critical.TransitHeatArcScale
import Critical.TransitHeatArc

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatTileInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def tileCost (x : UnitTorus × UnitTorus) (η Z : ℝ) :=
  let T := sandwich (d₀) z v.2.1 (V i)
  h.fixedCost (Nat.lt_of_succ_lt hj) hi z v V x.2 η Z +
    t₀*Real.sqrt (localEnergy (w₁₆) (T*Backheat.leg (x.2-x.1)) x.1 (24*(A^2*Real.sqrt t₀)))

/-- Both observations must use the same restart. The local mask budget
is charged at the right endpoint, the other term on the product window. -/
theorem tile_bound {d n k l : ℕ} {η C ε Z b D κ C' ε' : ℝ}
    (he : 0 ≤ ε) (hb : 0 ≤ b) (hp : PreparedWindow s d (n+1) b K η C ε D κ l)
    (hq : ArcWindow s (d+1) (2*n+3) η C' ε')
    (hk : j ≤ k) (hD : t₀ ≤ A^d*t₁) (ht : A*t₁ ≤ t₀)
    (hs : Cloud.CompactPast s.grid (fun l => h.mask l z) k n d A)
    (x : UnitTorus × UnitTorus)
    (hv : ∀ c, c = x.1 ∨ c = x.2 → h.Vacant z c (A^2*Real.sqrt t₀) (t₁/8) i (j+1))
    (hc : h.Follows z v V i (j+1)) (hZ : ∀ l ∈ Finset.Icc i (j+1), ‖V l‖ ≤ Z) :
    Backheat.reading (c₀) (sandwich (c₀) z v.2.1 (V (j+1))) x ≤
      A^((d+1+2)*(6*n+15))*h.tileCost hj hi z v V x η Z := by
  let T := sandwich (d₀) z v.2.1 (V i)
  have hj' := Nat.lt_of_succ_lt hj
  have hc' := hZ i (Finset.mem_Icc.mpr ⟨le_rfl,hi.le.trans (Nat.le_succ _)⟩)
  have hz : 0 ≤ Z := (norm_nonneg _).trans hc'
  have hu := hZ (j+1) (Finset.mem_Icc.mpr ⟨hi.le.trans (Nat.le_succ _),le_rfl⟩)
  have hh : ‖V (j+1)-V i‖ ≤ 2*Z :=
    (norm_sub_le _ _).trans ((add_le_add hu hc').trans_eq (two_mul _).symm)
  let F := h.fixedCost hj' hi z v V x.2 η Z
  have hf : Real.exp (-η*A)*(‖T‖+2*Z) ≤ F := le_add_of_nonneg_left
    (add_nonneg (norm_nonneg _) (mul_nonneg (s.grid.pos _).le (Real.sqrt_nonneg _)))
  have hf' : 0 ≤ F := le_trans (by positivity) hf
  let U := (A^(d+2))^(6*n+7)*F
  have hU : 0 ≤ U := mul_nonneg (pow_nonneg (pow_nonneg s.pos.le _) _) hf'
  let r := aperture A (2*n+3)*Real.sqrt (c₀).S
  have hr : r ≤ aperture A (n+1)*Real.sqrt t₀ := aperture_half n (h.shot_radius hj hy)
  have hr' := hr.trans (mul_le_mul_of_nonneg_right (aperture_le A (n+1)) (Real.sqrt_nonneg _))
  have hm := h.mask_impact hj' hi z v V he hb hp hk hD hs x.2 (hv _ (Or.inr rfl)) hc hZ
  have hm' : h.ActiveMajor z v V x.2 r i (j+1) (fun _ => responseGain m*U) := by
    intro l hl
    exact ⟨(hm l hl).1,fun a ha => (hm l hl).2 a (ha.trans (add_le_add hr le_rfl))⟩
  have hx : ∀ c, c = x.1 ∨ c = x.2 → h.Vacant z c r (t₁/8) i (j+1) :=
    fun c hc l hl hl' a ha => hv c hc l hl hl' a (ha.trans (add_le_add hr' le_rfl))
  have h₀ := s.grid.pos (j+1)
  have h₁ := s.grid.pos (i+1)
  have h₂ : 4*t₁ ≤ (c₀).S :=
    ((mul_le_mul_of_nonneg_right (by linarith only [s.large] : 4 ≤ A) h₁.le).trans ht).trans
      (h.shot_before hj hy)
  have h₃ : s.grid.t (j+1+1) ≤ A^(d+1)*t₁ := by
    rw [pow_succ',mul_assoc]
    exact (shot_step hj).trans (mul_le_mul (by linarith only [s.large]) hD h₀.le s.pos.le)
  have h₄ := h.bilinear_bound hj hy (hi.trans (Nat.lt_succ_self _)) z v V hq hU hz h₃ h₂
    hh x (mul_le_mul_of_nonneg_left hr' (by norm_num : (0:ℝ) ≤ 24)) hx hm' hc
  rw [pow_mul]
  have h₅ := hq.drift
  exact h₄.trans (normalize_arc n h₅.large (pow_nonneg s.pos.le _)
    (pow_le_pow_right₀ hp.drift.length (by omega))
    (rowGain_nonneg m (d+1) h₅.preimage s.pos.le) h₅.gain (Real.exp_pos _).le
    (c₀).positive.le ((h.shot_after hj hy).trans (shot_step hj)) (h.shot_unit hj hy)
    hz (norm_nonneg T) (Real.sqrt_nonneg _) hf)

end Room

end Gauge
end Critical.Shield.Method.Vary
