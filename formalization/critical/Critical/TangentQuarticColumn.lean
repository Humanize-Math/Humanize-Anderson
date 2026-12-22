import Critical.SpatialRestartFourthSync
import Critical.SpatialFourthLedgerAt

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance quarticColumnFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 590000
set_option Elab.async false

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



variable {hj : j < s.grid.k} {F ρ : ℝ} {h}

def ShortPower (h : s.Room w) (hj : j < s.grid.k) (z : ℕ → Ω) (C : ℝ) :=
  ∀ x l, Spatial.Fourth.Cost (h.selected hj z ((m.probes (r₁)).p l x)) (C*τ^2)

/-- The entry estimate retains separate budgets for short and long insertions. -/
structure DualPanel (h : s.Room w) (hj : j < s.grid.k) (z : ℕ → Ω)
    (M C D₀ F : ℝ) : Prop where
  full : h.Panel hj z M D₀ F
  short : h.ShortPower hj z C
  lower : 1 ≤ C

theorem update_quadratic (Q : C(UnitTorus,ℝ)) {Z : ℝ}
    (hu : Spatial.Fourth.Cost u Z) (x : UnitTorus) (R : ℝ) :
    ‖⟪s.update i (Spatial.Gate.cut x R (r₀) Q) u,u⟫_ℂ‖ ≤
      priceAt s i * (Spatial.Gate.mass x R (r₀) Q * Real.sqrt Z) := by
  let Φ := Sync.heat (s.grid.pos (i+1)) s.rolling_good.2.1.1
  let V := Spatial.Gate.cut x R (r₀) Q
  have hp := div_nonneg q.setup.nonneg (s.grid.pos (i+1)).le
  have hh := Spatial.Quartic.sync_cost (s.grid.pos (i+1)) s.rolling_good.2.1.1 hu
  have hj := hh.quadratic _ (mass_nn x R (r₀) Q)
    (cut_l2 x R (Real.sqrt_pos.mpr (s.grid.pos _)) Q)
  change ‖⟪((q.setup.M/(σ₀):ℝ):ℂ) • Φ.adjoint (perturbing V (Φ u)),u⟫_ℂ‖ ≤ _
  rw [inner_smul_left,Complex.conj_ofReal,ContinuousLinearMap.adjoint_inner_left,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left hj hp

theorem DualPanel.gate (p : h.DualPanel hj z M C D₀ F) (hp : RateProbes s K)
    (i : ℕ) (Q : C(UnitTorus,ℝ)) (hρ : 1 ≤ ρ) (x : UnitTorus) :
    ‖h.frozenVectorRate j z 0 (s.update i Q) x‖ ≤
      (priceAt s i*C^2*ρ)*Spatial.Gate.mass x (range₀) (Real.sqrt (s.grid.t (i+1))) Q +
      priceAt s i * ‖Q‖ * F := by
  have ht := s.grid.pos (j+1)
  have he : 0 ≤ priceAt s i := div_nonneg q.setup.nonneg (s.grid.pos _).le
  have hm := mass_nn x (range₀) (Real.sqrt (s.grid.t (i+1))) Q
  have hf := p.full.nonneg
  have hC := p.lower
  have hC' : 0 ≤ C := zero_le_one.trans hC
  rw [h.cut_effect (i:=i) hj hp,pi_norm_le_iff_of_nonneg (by positivity)]
  intro l
  obtain ⟨ε,r,c,hf'⟩ := p.full.test x l
  rw [Real.norm_eq_abs]
  refine (c.compressed _).trans (add_le_add ?_ ?_)
  · have hh := update_quadratic (s:=s) (i:=i) Q (p.short x l) x (range₀)
    rw [Real.sqrt_mul hC',Real.sqrt_sq ht.le] at hh
    refine (div_le_div_of_nonneg_right hh ht.le).trans ?_
    have h₀ : Real.sqrt C ≤ C^2*ρ :=
      (Real.sqrt_le_iff.mpr ⟨hC',by nlinarith only [hC]⟩).trans
        ((le_self_pow₀ hC (by decide : (2:ℕ) ≠ 0)).trans
          (le_mul_of_one_le_right (sq_nonneg _) hρ))
    rw [div_le_iff₀ ht]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h₀ ht.le) hm) he).trans_eq (by ring)
  · have hd := q.setup.pos
    have hr := c.hr
    exact mul_le_mul (update_norm _ _ _ (norm_nonneg Q)
      (fun y => (cut_size x _ _ Q y).trans
        (by simpa only [Real.norm_eq_abs] using Q.norm_coe_le_norm y)))
      hf' (by unfold entryBound; positivity) (by positivity)

end Room
end Gauge
end Critical.Shield.Method.Vary
