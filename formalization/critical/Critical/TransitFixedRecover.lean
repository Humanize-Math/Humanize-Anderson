import Critical.TransitFixedReturn
 
noncomputable section
namespace Critical.Shield.Frozen
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body RealAxis
open Method Method.Vary Method.Vary.Gauge Method.Vary.Gauge.Shot
open scoped FixedMass NNReal InnerProductSpace
local instance transitFixedRecoverInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
namespace Reference
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ} (h : s.Room w)
    (hj : j < s.grid.k) (z : ℕ → Ω) {a : HeatSymbol} (ha : Above h.symbol a)
    (v : Input) (D : UnitTorusOperator) (f : UnitTorusL2)

local notation "t₀" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "c₀" => h.frozenFace hj

variable {i : ℕ} (hi : i < s.grid.k) {x : UnitTorus} {R C D₀ κ ε F J₀ : ℝ}
local notation "d₀" => h.frozenFace hi
local notation "t₁" => s.grid.t (i+1)
local notation "h₈" => Shot.Backheat.double_pos (s.grid.pos (i+1))
local notation "h₁₆" => Shot.warm_pos (s.grid.pos (i+1))

open Shot.Backheat

theorem column {τ : ℝ} {hτ : 0 < τ} (hf : Prefilter hτ C 0 f) :
    ‖green h hj z ha f‖ ≤ columnSize (c₀) C := by
  rw [columnSize,h.frozen_time hj]
  exact (green_bound h hj z ha f hf.norm_bound).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (s.grid.pos _).le q.beta s.step)
      ((norm_nonneg _).trans hf.norm_bound))

theorem warmed (hij : i ≤ j) (hv : h.FrozenVacant z x R (t₁/8) i j) (he : 0 ≤ ε)
    (hf : Prefilter (h₈) C 0 f)
    (hr : Local.Ritz a (h.frozenLayer j z) (t₀) ε (testing R x) Set.univ f) :
    Prefilter (h₈) (h.compactPrice hj hi C) (h.warmLoss hj (i:=i) C ε)
      (returned (c₀) (d₀) z (adjusted h hj z ha f)) := by
  have ht := s.grid.pos (j+1)
  have hc : t₁/8 ≤ (d₀).S/8 := by rw [h.frozen_time hi]
  have hτ : t₁/8 ≤ t₀/8 :=
    div_le_div_of_nonneg_right (s.grid.increasing (Nat.succ_le_succ hij) hj) (by norm_num)
  have hg := column h hj z ha f hf
  have hh := heat_prefilter (h₈) (Backheat.double_pos ht) hτ
    (Backheat.boost a ht (green h hj z ha f))
  rw [Backheat.heat_boost] at hh
  have hb : Prefilter (h₈) (2/(c₀).S * columnSize (c₀) C) 0
      (Screen.corr a (t₀) (green h hj z ha f)) := by
    refine hh.mono (((Backheat.boost a ht).le_opNorm _).trans (mul_le_mul ?_ hg
      (norm_nonneg _) (div_nonneg (by norm_num) (c₀).positive.le))) le_rfl
    rw [h.frozen_time hj]
    exact Backheat.boost_norm _ _
  obtain ⟨u,hu,hu'⟩ := approximation h hj z ha f he hr
  have hu₀ := h.frozen_through (hτ:=h₈) z hij hv hu hg hu'
  rw [returned_eq,bridge,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply (Screen.corr a _)]
  exact (hf.sub (hu₀.add (hb.sub (Backheat.earlier (d₀) (h₈) hc hg)))).mono
    (by simp only [Room.compactPrice,columnSize,h.face_time,h.frozen_time]; exact le_of_eq (by ring))
    (by simp only [Room.warmLoss,columnSize,h.face_time,h.frozen_time]; exact le_of_eq (by ring))

def expense (a : HeatSymbol) (R D κ ε C b K : ℝ) :=
  loss h hj z hi a R D κ ε (columnSize (c₀) C)
    (Real.exp (-(2*b/3)*(R/Real.sqrt t₀))*K)

private theorem convert_time {τ τ' : ℝ} {M E : ℝ} {f : UnitTorusL2}
    (hτ : 0 < τ) (hτ' : 0 < τ') (he : τ = τ') (hf : Prefilter hτ M E f) :
    Prefilter hτ' M E f := by
  subst τ'
  exact hf

/-- The restarted wave uses precisely the same earlier heat time and
radius as for the original decision rule. -/
theorem recovered {G : KineticMatrix} (hG : matrixCube G (1/8))
    (h₀ : Above h.symbol (matrixHeat G hG))
    (hc : HeatControl D₀ κ) (hd : 0 ≤ D₀)
    (ht : Real.sqrt t₀ ≤ 1) (hp : 2*Real.pi*Real.sqrt t₀ ≤ 1)
    (hij : i ≤ j) (hR : Real.sqrt t₀ ≤ R) {b K : ℝ} (hb : 0 ≤ b)
    (hl : m.Localized (Real.sqrt t₀) b K) (he : 0 ≤ ε)
    (hv : h.FrozenVacant z x R (t₁/8) i j) (u)
    (hf : Prefilter (h₈) C 0 ((m.probes (Real.sqrt t₀)).p u x))
    (hr : Local.Ritz (matrixHeat G hG) (h.frozenLayer j z) (t₀) ε (testing R x)
        Set.univ ((m.probes (Real.sqrt t₀)).p u x))
    {n : ℕ} (hn : 0 < n) :
    let f := (m.probes (Real.sqrt t₀)).p u x
    let M := h.compactPrice hj hi C
    let E := h.warmLoss hj (i := i) C ε
    let J := expense h hj z hi (matrixHeat G hG) R D₀ κ ε C b K
    let f' := adjusted h hj z h₀ f
    Tight (h₁₆) x (24*R) M (Backheat.total (t₁/16) (4*R) n M E J)
      (returned (c₀) (d₀) z f') ∧ ‖(c₀).G z f'‖ ≤ columnSize (c₀) C := by
  intro f M E J f'
  have hg := column h hj z h₀ f hf
  have hw := warmed h hj z h₀ f hi hij hv he hf hr
  have hs : 0 < Real.sqrt t₀ := Real.sqrt_pos.mpr (s.grid.pos _)
  have h' := close_return h hj z hi hG h₀ hc hd ht hp hij hR he
    (localized_probe hs ht hb (hs.trans_le hR) hl x u) hr hg
  have h₂ : Prefilter (show 0 < 2*(t₁/16) from mul_pos (by norm_num) (h₁₆)) M E
      (returned (c₀) (d₀) z f') := convert_time (h₈) _ (by ring) hw
  refine ⟨?_,(congrArg norm (adjusted_green h hj z h₀ f)).le.trans hg⟩
  rw [show 24*R = 6*(4*R) by ring]
  exact tight (h₁₆) hn (by have := hs.trans_le hR; positivity) h₂ h'

end Reference
end Critical.Shield.Frozen
