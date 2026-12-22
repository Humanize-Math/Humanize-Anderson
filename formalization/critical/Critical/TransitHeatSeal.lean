import Critical.TransitHeatPartial
import Critical.TransitHeatPrepared

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatSealInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def edgePrice (C : ℝ) :=
  let F := columnSize (c₀) C
  C + (Shot.price s i j*F + (2/t₀+2/t₁)*F)

def edgeWarm (C ε : ℝ) :=
  Shot.price s i j*(leak ⌊A⌋₊ * columnSize (c₀) C + t₀*Real.sqrt (ε/γ))

def edgeTail (R D κ ε C b : ℝ) :=
  h.edgeLoss hj hy hi z R D κ ε (columnSize (c₀) C)
    (Real.exp (-(2*b/3)*(R/Real.sqrt t₀))*C)

theorem edge_recovered {R D κ ε C b : ℝ} {x : UnitTorus}
    (hc : HeatControl D κ) (hd : 0 ≤ D)
    (hp : 2*Real.pi*Real.sqrt t₀ ≤ 1) (hs : 4*t₁ ≤ t₀)
    (hR : Real.sqrt t₀ ≤ R) (hb : 0 ≤ b) (hw : PulseWeight b C)
    (he : 0 ≤ ε) (hv : h.Vacant z x R (t₁/8) i j)
    (hr : Local.Ritz h.symbol (h.layer j z) t₀ ε (testing R x)
        Set.univ (Backheat.pulse (c₀) x)) {n : ℕ} (hn : 0 < n) :
    let f := Backheat.pulse (c₀) x
    let M := h.edgePrice (i := i) hj hy C
    let E := h.edgeWarm (i := i) hj hy C ε
    let J := h.edgeTail hj hy hi z R D κ ε C b
    Tight (w₁₆) x (24*R) M (Backheat.total (t₁/16) (4*R) n M E J) (returned (c₀) (d₀) z f) ∧
      ‖(c₀).G z f‖ ≤ columnSize (c₀) C := by
  intro f M E J
  have ht := h.shot_unit hj hy
  have ha := (c₀).positive
  have h₀ := (Real.sqrt_pos.mpr ha).trans_le hR
  have hf := hw.preimage (c₀) hb ht (w₈) (by linarith only [hs]) x
  have hg : ‖(c₀).G z f‖ ≤ columnSize (c₀) C :=
    (((c₀).G z).le_opNorm _).trans (mul_le_mul (show ‖(c₀).G z‖ ≤ t₀/β from
      ((c₀).solve z).choose_spec.2) hf.norm_bound (norm_nonneg _) (div_nonneg ha.le q.beta.le))
  obtain ⟨u,hu,hu'⟩ := h.shot_ritz hj hy z he hr
  have hv' := h.prefilter_through (hτ := w₈) z hi.le hv hu hg hu'
  rw [h.potential,h.potential] at hv'
  have hu₈ : t₁/8 ≤ (d₀).S/8 := by rw [h.face_time (hi.trans hj)]
  have he' := (Backheat.move_prefilter (c₀) (d₀) z
    (div_le_div_of_nonneg_right (h.shot_order hj hy hi) (by norm_num)) hu₈ hf hv').1
  rw [h.face_time (hi.trans hj)] at he'
  have hl := h.edge_close hj hy hi z hc hd hp hR he (hw.confined (c₀) hb ht x h₀) hr hg
  have he₂ : Prefilter (show 0 < 2*(t₁/16) from mul_pos (by norm_num) (w₁₆)) M E
      (returned (c₀) (d₀) z f) := by
    have hh : ∀ {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r'), r = r' →
        Prefilter hr M E (returned (c₀) (d₀) z f) →
        Prefilter hr' M E (returned (c₀) (d₀) z f) := by
      intro r r' hr hr' heq
      subst r'
      exact id
    exact hh (w₈) _ (by ring) he'
  refine ⟨?_,hg⟩
  rw [show 24*R = 6*(4*R) by ring]
  exact tight (w₁₆) hn (by positivity) he₂ hl

end Room

end Gauge
end Critical.Shield.Method.Vary
