import Critical.AnnulusFreeGradientTwinResponse
import Critical.AnnulusFreeGradientTwinPanel
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusTwinMixInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2


open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R : ℝ} {f : UnitTorusDomain}


open Spatial.Gate
variable {i : ℕ} {u : UnitTorusL2} {C T D₀ M : ℝ} {z : ℕ → Ω}
local notation "μ" => (volume : Measure UnitTorus)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₀" => Real.sqrt (σ₀)
local notation "r₁" => Real.sqrt τ
local notation "range₀" => m.C*(⌊A⌋₊:ℝ)*(r₁)

set_option Elab.async false
variable {hj : j < s.grid.k} {F ρ : ℝ}


variable {h} {z' : ℕ → Ω} {U E : ℝ}


variable {L Y : ℝ}


variable {G : ℝ}


variable {c : ℝ}

theorem Panel.direction_norm (p : h.Panel hj z M C F)
    (x : UnitTorus) (D : Op) (hU : 0 ≤ U)
    (hu : ∀ l, let v := h.selected hj z ((m.probes (r₁)).p l x)
      ‖⟪D v,v⟫_ℂ‖/τ ≤ U) :
    ‖h.frozenVectorRate j z 0 D x‖ ≤ U + ‖D‖*F := by
  have hf := p.nonneg
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro l
  obtain ⟨ε,r,b,hb⟩ := p.test x l
  rw [Real.norm_eq_abs]
  exact (b.compressed D).trans (add_le_add (hu l)
    (mul_le_mul_of_nonneg_left hb (norm_nonneg _)))

def pairedGain (G L : ℝ) := 3*(G*L*(1+L))

private theorem mix_cost {W V : ℝ} (hc : 1 ≤ c) (he : c*E ≤ 1)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hl : 0 ≤ L) (hg : 0 ≤ G)
    (h : W ≤ G*L*(1+L)*((U/c+2*V)+E*(U+V))) :
    c*W ≤ pairedGain G L * (U+c*V) := by
  have hc' := zero_lt_one.trans_le hc
  have hh : c*((U/c+2*V)+E*(U+V)) ≤ 3*(U+c*V) := by
    rw [mul_add,mul_add,mul_div_cancel₀ _ hc'.ne',← mul_assoc c E]
    have h₀ := mul_le_of_le_one_left (add_nonneg hU hV) he
    linarith only [h₀,hU,le_mul_of_one_le_left hV hc]
  refine (mul_le_mul_of_nonneg_left h hc'.le).trans ?_
  rw [mul_left_comm c,pairedGain,mul_assoc 3,mul_left_comm 3]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

structure SensorPair (h : s.Room w) (hj : j < s.grid.k) (z z' : ℕ → Ω)
    (x : UnitTorus) (K M C F G L c : ℝ) : Prop where
  probes : RateProbes s K
  cutoff : PairDifferential ψ 2 G
  threshold : ProbeDifferential m (K^2/(δ₀)) L
  left : h.Panel hj z M C F
  right : h.Panel hj z' M C F
  base : 1 ≤ c
  input : auxiliary s j z x = auxiliary s j z' x
  drive : ‖h.drive j z x - h.drive j z' x‖ ≤ L*(1/c)
  vector : ∀ y, dist y x ≤ r₁ → ‖h.frozenVector j z y-h.frozenVector j z' y‖ ≤ 1/c

theorem SensorPair.response (p : h.SensorPair hj z z' x K M C F G L c)
    (D : Op) (hU : 0 ≤ U)
    (hs : ∀ y, dist y x ≤ r₁ → ∀ l, let f := (m.probes (r₁)).p l y
      let v := h.selected hj z f
      let u := h.selected hj z' f
      c*(‖⟪D v,v⟫_ℂ - ⟪D u,u⟫_ℂ‖/τ) ≤ U ∧ ‖⟪D u,u⟫_ℂ‖/τ ≤ U) :
    c*‖h.frozenRate j z 0 D x-h.frozenRate j z' 0 D x‖ ≤
      pairedGain G L * (U+c*(‖D‖*F)) := by
  have hc := zero_lt_one.trans_le p.base
  have hf := p.left.nonneg
  apply mix_cost (E:=1/c) p.base (by rw [mul_one_div,div_self hc.ne'])
    hU (by positivity) p.threshold.nonneg (zero_le_one.trans p.cutoff.positive)
  refine drive_response p.cutoff D (by positivity) (by positivity) (by positivity) x
    p.drive hj p.probes p.threshold p.vector ?_ ?_
  · intro y hy
    refine p.left.direction_pair p.right y D (by positivity) ?_
    intro l
    exact (le_div_iff₀' hc).mpr (hs y hy l).1
  · intro y hy
    exact p.right.direction_norm y D hU fun l => (hs y hy l).2

theorem SensorPair.jitter (p : h.SensorPair hj z z' x K M C F G L c) (J : C(UnitTorus,ℝ)) :
    c*‖h.jitterImpulse j z J x-h.jitterImpulse j z' J x‖ ≤
      G*L*jitter_control.choose*‖J x‖ := by
  have hc := zero_lt_one.trans_le p.base
  refine (mul_le_mul_of_nonneg_left (drive_jitter p.cutoff J (by positivity : 0 ≤ 1/c)
    p.threshold.nonneg x p.input p.drive) hc.le).trans_eq ?_
  field_simp
  ring

end Room
end Gauge
end Critical.Shield.Method.Vary
