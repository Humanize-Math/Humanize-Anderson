import Critical.TransitHeatEdgeReady
import Critical.TransitHeatArcPrice

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatArcInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


variable (v : Input) (V : ℕ → UnitTorusOperator)

theorem bilinear_bound {C ε Z U η H : ℝ} {d n : ℕ}
    (hk : ArcWindow s d n η C ε) (hU : 0 ≤ U) (hZ : 0 ≤ Z)
    (ht : s.grid.t (j+1) ≤ A^d*t₁) (ha : 4*t₁ ≤ t₀)
    (hv : ‖V j-V i‖ ≤ 2*Z) (x : UnitTorus × UnitTorus)
    (hH : 24*(aperture A n*Real.sqrt t₀) ≤ H)
    (hx : ∀ c, c = x.1 ∨ c = x.2 → h.Vacant z c (aperture A n*Real.sqrt t₀) (t₁/8) i j)
    (hm : h.ActiveMajor z v V x.2 (aperture A n*Real.sqrt t₀) i j (fun _ => responseGain m*U))
    (hu : h.Follows z v V i j) :
    let T := sandwich (d₀) z v.2.1 (V i)
    let L := Real.sqrt (localEnergy (w₁₆) (T*Backheat.leg (x.2-x.1)) x.1 H)
    let X := A^(d+2)
    Backheat.reading (c₀) (sandwich (c₀) z v.2.1 (V j)) x ≤
      4*(t₀*(X^7*(L+Real.exp (-η*A)*(‖T‖+Z))) + rowGain m A d C ε * U) := by
  intro T L X
  have hp := hk.drift
  have h₀ := (c₀).positive
  have h₁ : 0 < aperture A n := (by norm_num : (0:ℝ) < 2).trans_le hk.length
  have hh : 0 < H := lt_of_lt_of_le (by positivity) hH
  obtain ⟨hl,hu',_⟩ := hk.active h hj hy hi ht ha z x.1 (hx _ (Or.inl rfl))
  obtain ⟨hr,hv',hr'⟩ := hk.active h hj hy hi ht ha z x.2 (hx _ (Or.inr rfl))
  obtain ⟨u,h₂,h₃⟩ := h.shot_ritz hj hy z hk.positive hr'
  have hg := h.patch_bound z v V hm h₂ hv' h₃ (h.charges z v V hu hi.le le_rfl)
  have heq : (c₀).b.ref.D = (d₀).b.ref.D :=
    (h.kinetic_stage j).trans (h.kinetic_stage i).symm
  have he := Backheat.bilinear (c₀) (d₀) z (x := x) heq hh
    (hl.extend (by simpa using hH) le_rfl le_rfl)
    (hr.extend (by simpa using hH) le_rfl le_rfl) hu' v.2.1 (V j) (V i) hg
  have hz : payment s i j (fun _ => responseGain m*U) =
      Shot.price s i j * (responseGain m*U) := by
    rw [payment,Shot.price,Finset.sum_mul]
  have hb : (d₀).S ≤ t₀ := (h.face_time (hi.trans hj)).trans_le (h.shot_order hj hy hi)
  have hpp := Shot.price_nonneg s i j
  have hq := (mul_le_mul_of_nonneg_right (h.shot_after hj hy) hpp).trans (arc_price hj ht)
  dsimp only at he
  rw [hz] at he
  exact he.trans (arc_norm (c₀) (d₀) hp (h.shot_unit hj hy) hb hU hZ (Real.sqrt_nonneg _)
    (norm_nonneg _) hq hpp hv (norm_nonneg _))

end Room

end Gauge
end Critical.Shield.Method.Vary
