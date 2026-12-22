import Critical.TransitHeatReturn
import Critical.TransitHeatProbe
import Critical.TransitHeatBudget

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatSampleInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

private theorem transfer_heat {τ τ' : ℝ} {M E : ℝ} {f : UnitTorusL2}
    (hτ : 0 < τ) (hτ' : 0 < τ') (he : τ = τ') (hf : Prefilter hτ M E f) :
    Prefilter hτ' M E f := by
  subst τ'
  exact hf

namespace Room

variable (h : s.Room w) {i : ℕ} (hj : j < s.grid.k) (hi : i < s.grid.k)
    (z : ℕ → Ω) {x : UnitTorus} {R D κ ε F J C : ℝ}
local notation "c₀" => h.faceContact hj
local notation "d₀" => h.faceContact hi
local notation "t₀" => s.grid.t (j+1)
local notation "t₁" => s.grid.t (i+1)
local notation "γ" => 10*q.setup.δ
local notation "h₈" => Shot.Backheat.double_pos (s.grid.pos (i+1))
local notation "h₁₆" => Shot.warm_pos (s.grid.pos (i+1))

def compactPrice (C : ℝ) :=
  let F := columnSize (c₀) C
  C + (Shot.price s i j*F + (2/(c₀).S+2/(d₀).S)*F)

def warmLoss (C ε : ℝ) :=
  Shot.price s i j*(leak ⌊A⌋₊ * columnSize (c₀) C + t₀*Real.sqrt (ε/γ))

def windowLoss (R D κ ε C b K : ℝ) :=
  h.returnLoss hj hi z R D κ ε (columnSize (c₀) C)
    (Real.exp (-(2*b/3)*(R/Real.sqrt t₀))*K)

/-- Recovery, with its input and all tails expressed on the actual measured sample
and at the standard warm time of the earlier chart. -/
theorem recovered (hc : HeatControl D κ) (hd : 0 ≤ D)
    (ht : Real.sqrt t₀ ≤ 1) (hp : 2*Real.pi*Real.sqrt t₀ ≤ 1)
    (hij : i ≤ j) (hR : Real.sqrt t₀ ≤ R) {b K : ℝ} (hb : 0 ≤ b)
    (hl : m.Localized (Real.sqrt t₀) b K) (he : 0 ≤ ε)
    (hv : h.Vacant z x R (t₁/8) i j) (a)
    (hf : Prefilter (h₈) C 0 ((m.probes (Real.sqrt t₀)).p a x))
    (hr : Local.Ritz h.symbol (h.layer j z) t₀ ε (testing R x)
        Set.univ ((m.probes (Real.sqrt t₀)).p a x))
    {n : ℕ} (hn : 0 < n) :
    let f := (m.probes (Real.sqrt t₀)).p a x
    let M := h.compactPrice hj hi C
    let E := h.warmLoss hj (i := i) C ε
    let J := h.windowLoss hj hi z R D κ ε C b K
    Tight (h₁₆) x (24*R) M (Backheat.total (t₁/16) (4*R) n M E J) (returned (c₀) (d₀) z f) ∧
      ‖(c₀).G z f‖ ≤ columnSize (c₀) C := by
  intro f M E J
  have ha : t₁/8 ≤ (c₀).S/8 := by
    rw [h.face_time hj]
    exact div_le_div_of_nonneg_right (s.grid.increasing (Nat.succ_le_succ hij) hj) (by norm_num)
  have hc' : t₁/8 ≤ (d₀).S/8 := by rw [h.face_time hi]
  have hw := h.prefilter_solution hj z hij hv he hf hr
  rw [h.potential,h.potential] at hw
  obtain ⟨hu,hg⟩ := Backheat.move_prefilter (c₀) (d₀) z ha hc' hf hw
  have hs : 0 < Real.sqrt t₀ := Real.sqrt_pos.mpr (s.grid.pos _)
  have h₀ := hs.trans_le hR
  have h' := h.returned_close hj hi z hc hd ht hp hij hR he
    (localized_probe hs ht hb h₀ hl x a) hr hg
  have h₂ : Prefilter (show 0 < 2*(t₁/16) from mul_pos (by norm_num) (h₁₆)) M E
      (returned (c₀) (d₀) z f) := by
    exact transfer_heat (h₈) _ (by ring) hu
  refine ⟨?_,hg⟩
  rw [show 24*R = 6*(4*R) by ring]
  exact tight (h₁₆) hn (by positivity) h₂ h'

end Room

end Gauge
end Critical.Shield.Method.Vary
